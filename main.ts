// Nonogram solver — make.fun bounty nonogram-solver-01-run-20261202.
// Strategy FINAL v3.1 (DESIGN.md, locked 2 Dec 2026 ~02:00 WIB):
//   small-medium (WxH <= 2500): probe + incremental DFS (cap 150,000 CU),
//     fallback BP-Decimation if DFS fails.
//   large (WxH > 2500): lineSolve root -> Pass R Repair first (long-sweep 95x
//     damp 0.35 gamma 1.0 + erasure repair cap 20,000 CU, fractions [0.03, 0.15],
//     dfsCap 15,000 CU) -> Pass 1 attempt-0 BP-Decimation (cap1 =
//     min(48,000, remaining/unattempted)) -> Pass 2 greedy continuation attempt>=1
//     (cap2 = min(PER_LARGE - cuAttempt0, remaining)).
//   GLOBAL 300,000 CU, PER_LARGE 110,000 CU. All budgets are WORK-based
//   (line solves), NEVER wall-clock based — deterministic.
//   Fallback-first: '.' grids are written for all 10 puzzles first, then
//   overwritten only by solutions that pass full verify().
// solveLine/lineSolve/probe/verify come from nonogram.mjs (kit, verbatim).
// bpLine / DFS / BP-Decimation / Repair were written in this session from DESIGN.md.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { gridText, readPuzzle } from './puzzle.mjs';
import {
  UNKNOWN, FILLED, EMPTY,
  solveLine, lineSolve, probe, verify, lineClue,
} from './nonogram.mjs';

const GLOBAL_BUDGET = 300000;
const PER_LARGE = 110000;
const DFS_CAP_SMALL = 150000;
const REPAIR_CAP = 20000;
const REPAIR_DFS_CAP = 15000;

// ================= BP: Weighted Line-DP (Forward-Backward) =================
const EPS = 1e-3;
const LMAX = 72, KMAX = 38;
const w0 = new Float64Array(LMAX);
const w1 = new Float64Array(LMAX);
const prefW1 = new Float64Array(LMAX + 1);
const invPrefW1 = new Float64Array(LMAX + 1);
const emptyBefore = new Int32Array(LMAX + 1);
const fwd = new Float64Array(KMAX * (LMAX + 1));
const bwd = new Float64Array(KMAX * (LMAX + 2));

function mulberry32(a) {
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// bpLine(line, L, clue, msgIn, msgOut, postOut, gamma): exact, Forward-Backward.
// Returns false when the line has no fitting placement (contradiction).
function bpLine(line, L, clue, msgIn, msgOut, postOut, gamma) {
  const k = clue.length;
  if (k === 0) {
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) return false;
      msgOut[c] = EPS; postOut[c] = 0.0;
    }
    return true;
  }
  emptyBefore[0] = 0; prefW1[0] = 1.0; invPrefW1[0] = 1.0;
  for (let i = 0; i < L; i++) {
    if (line[i] === FILLED) { w1[i] = 1.0; w0[i] = 0.0; }
    else if (line[i] === EMPTY) { w1[i] = 0.0; w0[i] = 1.0; }
    else {
      const p = msgIn[i];
      if (p >= 0.5) { w1[i] = 1.0; w0[i] = (1.0 - p) / p; }
      else { w0[i] = 1.0; w1[i] = p / (1.0 - p); }
    }
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    const pw = prefW1[i] * (line[i] === EMPTY ? 1.0 : w1[i]);
    prefW1[i + 1] = pw;
    invPrefW1[i + 1] = 1.0 / pw;
  }
  const W1 = L + 1;
  fwd[0] = 1.0;
  for (let i = 1; i <= L; i++) fwd[i] = fwd[i - 1] * w0[i - 1];
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1], row = j * W1, prev = (j - 1) * W1;
    fwd[row] = 0.0;
    for (let i = 1; i <= L; i++) {
      let v = fwd[row + i - 1] * w0[i - 1];
      const s = i - len;
      if (s >= 0 && emptyBefore[i] === emptyBefore[s]) {
        const bw = prefW1[i] * invPrefW1[s];
        if (j === 1) v += fwd[s] * bw;
        else if (s >= 1 && w0[s - 1] > 0.0) v += fwd[prev + s - 1] * w0[s - 1] * bw;
      }
      fwd[row + i] = v;
    }
  }
  const Z = fwd[k * W1 + L];
  if (!(Z > 0.0)) return false;
  const W2 = L + 2, last = k * W2;
  bwd[last + L] = 1.0; bwd[last + L + 1] = 0.0;
  for (let i = L - 1; i >= 0; i--) bwd[last + i] = w0[i] * bwd[last + i + 1];
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], row = j * W2, nxt = (j + 1) * W2;
    bwd[row + L] = 0.0; bwd[row + L + 1] = 0.0;
    for (let i = L - 1; i >= 0; i--) {
      let v = w0[i] * bwd[row + i + 1];
      const e = i + len;
      if (e <= L && emptyBefore[e] === emptyBefore[i]) {
        const bw = prefW1[e] * invPrefW1[i];
        if (j === k - 1) v += bw * bwd[last + e];
        else if (e < L && w0[e] > 0.0) v += bw * w0[e] * bwd[nxt + e + 1];
      }
      bwd[row + i] = v;
    }
  }
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) { postOut[c] = 1.0; msgOut[c] = 1.0 - EPS; continue; }
    if (line[c] === EMPTY) { postOut[c] = 0.0; msgOut[c] = EPS; continue; }
    let s0 = 0.0;
    for (let j = 0; j <= k; j++) s0 += fwd[j * W1 + c] * bwd[j * W2 + c + 1];
    const z0 = w0[c] * s0;
    let z1 = Z - z0;
    if (z1 < 0.0) z1 = 0.0;
    postOut[c] = z1 / Z;
    const s1 = z1 / w1[c];
    let ext;
    if (s0 <= 0.0) ext = 1.0 - EPS;
    else if (s1 <= 0.0) ext = EPS;
    else {
      const r = s1 / s0;
      let ratio;
      if (gamma === 1.0) ratio = r;
      else if (gamma === 0.75) { const sr = Math.sqrt(r); ratio = sr * Math.sqrt(sr); }
      else if (gamma === 0.5) ratio = Math.sqrt(r);
      else if (gamma === 0.875) { const sr = Math.sqrt(r), s4 = Math.sqrt(sr); ratio = sr * s4 * Math.sqrt(s4); }
      else ratio = Math.pow(r, gamma);
      ext = ratio / (1.0 + ratio);
      if (ext < EPS) ext = EPS; else if (ext > 1.0 - EPS) ext = 1.0 - EPS;
    }
    msgOut[c] = ext;
  }
  return true;
}

// ================= Incremental DFS (small-medium) =================
const COUNT_CAP = 4096;
const PLACE_CAP = 32;
const ENUM_CAP = 2048;

// Placement enumerator (fixed: a non-last block is rejected when the cell
// after the block is FILLED; the last block recurses from s+len, not s+len+1).
function placements(line, clue, cap) {
  const L = line.length, k = clue.length, out = [];
  const cur = new Int8Array(L).fill(EMPTY);
  const need = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) need[j] = need[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  const rec = (j, pos) => {
    if (out.length >= cap) return;
    if (j === k) {
      for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    for (let s = pos; s + len <= L; s++) {
      if (s + len + need[j + 1] > L) break;
      let ok = true;
      for (let i = pos; i < s; i++) if (line[i] === FILLED) { ok = false; break; }
      if (!ok) continue;
      for (let i = s; i < s + len; i++) if (line[i] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      if (j + 1 < k && line[s + len] === FILLED) continue;
      for (let i = s; i < s + len; i++) cur[i] = FILLED;
      rec(j + 1, j + 1 < k ? s + len + 1 : s + len);
      for (let i = s; i < s + len; i++) cur[i] = EMPTY;
      if (out.length >= cap) return;
      if (line[s] === FILLED) break;
    }
  };
  rec(0, 0);
  return out;
}

// Allocation-free DP placement count (static scratch, stride 38, capped).
const countBuf = new Float64Array(71 * 38);
function countPlacementsT(line, clue, cap) {
  const S = 38;
  const L = line.length, k = clue.length;
  const f = countBuf;
  f[0] = 1;
  for (let j = 1; j <= k; j++) f[j] = 0;
  for (let i = 1; i <= L; i++) {
    const base = i * S, prev = (i - 1) * S;
    f[base] = line[i - 1] === FILLED ? 0 : f[prev];
    for (let j = 1; j <= k; j++) {
      let v = line[i - 1] === FILLED ? 0 : f[prev + j];
      const len = clue[j - 1];
      if (i >= len) {
        let ok = true;
        for (let t = i - len; t < i; t++) if (line[t] === EMPTY) { ok = false; break; }
        if (ok && i - len > 0 && line[i - len - 1] === FILLED) ok = false;
        if (ok) v += i - len === 0 ? (j === 1 ? 1 : 0) : f[(i - len - 1) * S + j - 1];
      }
      f[base + j] = v >= cap ? cap : v;
    }
  }
  return f[L * S + k];
}

function solveDFS(puzzle, maxCU = 500000) {
  const BUDGET = maxCU;
  const { width: W, height: H } = puzzle;
  let work = 0, out = false, nodes = 0;
  const rowBuf = new Int8Array(W), colBuf = new Int8Array(H);

  function propagate(grid, changed) {
    const dr = new Uint8Array(H), dc = new Uint8Array(W);
    for (const c of changed) { dr[(c / W) | 0] = 1; dc[c % W] = 1; }
    const r = lineSolve(puzzle, grid, BUDGET - work, dr, dc);
    work += r.work;
    if (work > BUDGET) out = true;
    return r.status;
  }
  function pickLine(grid) {
    let best = null, bestC = Infinity, loose = null, looseN = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n === 0) continue;
      if (n < looseN) { looseN = n; loose = { dir: 0, idx: y }; }
      for (let x = 0; x < W; x++) rowBuf[x] = grid[y * W + x];
      const c = countPlacementsT(rowBuf, puzzle.rows[y], COUNT_CAP);
      if (c >= 2 && c < bestC) { bestC = c; best = { dir: 0, idx: y, count: c }; if (c === 2) break; }
    }
    for (let x = 0; x < W && bestC > 2; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n === 0) continue;
      if (n < looseN) { looseN = n; loose = { dir: 1, idx: x }; }
      for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
      const c = countPlacementsT(colBuf, puzzle.cols[x], COUNT_CAP);
      if (c >= 2 && c < bestC) { bestC = c; best = { dir: 1, idx: x, count: c }; if (c === 2) break; }
    }
    return best ?? (loose ? { ...loose, count: Infinity } : null);
  }
  function getLine(grid, dir, idx, buf) {
    if (dir === 0) { for (let x = 0; x < W; x++) buf[x] = grid[idx * W + x]; return puzzle.rows[idx]; }
    for (let y = 0; y < H; y++) buf[y] = grid[y * W + idx];
    return puzzle.cols[idx];
  }
  function setLine(grid, dir, idx, place) {
    const changed = [];
    if (dir === 0) {
      for (let x = 0; x < W; x++) {
        const c = idx * W + x;
        if (grid[c] !== place[x]) { grid[c] = place[x]; changed.push(c); }
      }
    } else {
      for (let y = 0; y < H; y++) {
        const c = y * W + idx;
        if (grid[c] !== place[y]) { grid[c] = place[y]; changed.push(c); }
      }
    }
    return changed;
  }
  function visit(grid, changed) {
    if (out) return null;
    nodes++;
    const st = propagate(grid, changed);
    if (out || st === 'contradiction') return null;
    if (st === 'solved') return grid;
    const pick = pickLine(grid);
    if (!pick) return null;
    if (pick.count <= PLACE_CAP) {
      const buf = pick.dir === 0 ? rowBuf : colBuf;
      const clue = getLine(grid, pick.dir, pick.idx, buf);
      const pls = placements(buf, clue, PLACE_CAP + 1);
      if (pls.length === pick.count) {
        for (const p of pls) {
          const g = grid.slice();
          const ch = setLine(g, pick.dir, pick.idx, p);
          const s = visit(g, ch);
          if (s) return s;
          if (out) return null;
        }
        return null;
      }
    }
    // Fraction cell branch: pick the unknown cell whose FILLED fraction is
    // most skewed, branch on the majority value first. When enumeration is
    // truncated, fall back to the first unknown cell, FILLED first.
    let cell = -1, firstVal = FILLED;
    {
      const buf = pick.dir === 0 ? rowBuf : colBuf;
      const clue = getLine(grid, pick.dir, pick.idx, buf);
      const pls = placements(buf, clue, ENUM_CAP);
      if (pls.length < ENUM_CAP && pls.length >= 2) {
        const L = buf.length;
        let bestSkew = -1, bestCell = -1, bestFrac = 0.5;
        for (let i = 0; i < L; i++) {
          if (buf[i] !== UNKNOWN) continue;
          let f = 0;
          for (const p of pls) if (p[i] === FILLED) f++;
          const frac = f / pls.length;
          const skew = Math.abs(frac - 0.5);
          if (skew > bestSkew) {
            bestSkew = skew; bestFrac = frac;
            bestCell = pick.dir === 0 ? pick.idx * W + i : i * W + pick.idx;
          }
        }
        if (bestCell >= 0) { cell = bestCell; firstVal = bestFrac >= 0.5 ? FILLED : EMPTY; }
      }
    }
    if (cell < 0) {
      if (pick.dir === 0) for (let x = 0; x < W; x++) if (grid[pick.idx * W + x] === UNKNOWN) { cell = pick.idx * W + x; break; }
      else for (let y = 0; y < H; y++) if (grid[y * W + pick.idx] === UNKNOWN) { cell = y * W + pick.idx; break; }
      firstVal = FILLED;
    }
    for (const v of [firstVal, firstVal === FILLED ? EMPTY : FILLED]) {
      const g = grid.slice();
      g[cell] = v;
      const s = visit(g, [cell]);
      if (s) return s;
      if (out) return null;
    }
    return null;
  }
  const g = new Int8Array(W * H);
  const rootCap = W * H <= 2500 ? 150000 : 30000;
  const pr = probe(puzzle, g, rootCap);
  work += pr.work;
  if (pr.status === 'solved') return { solution: g, work, complete: true, nodes };
  if (pr.status === 'contradiction') return { solution: null, work, complete: true, nodes };
  const sol = visit(g, []);
  return { solution: sol, work, complete: !out, nodes };
}

// ================= BP-Decimation (large puzzles) =================
const topCell = new Int32Array(5);
const topConfA = new Float64Array(5);
const topPostA = new Float64Array(5);
const candConf = new Float64Array(72 * 72);
const candPost = new Float64Array(72 * 72);

function clamp(v, lo, hi) { return v < lo ? lo : v > hi ? hi : v; }

// Minimal tail DFS: first UNKNOWN cell, FILLED first, incremental lineSolve.
function tailDFS(puzzle, startGrid, maxWork) {
  const { width: W, height: H } = puzzle;
  let work = 0, out = false;
  function visit(g, changed) {
    const dr = new Uint8Array(H), dc = new Uint8Array(W);
    for (const c of changed) { dr[(c / W) | 0] = 1; dc[c % W] = 1; }
    const r = lineSolve(puzzle, g, maxWork - work, dr, dc);
    work += r.work;
    if (work > maxWork) { out = true; return null; }
    if (r.status === 'solved') return g;
    if (r.status === 'contradiction') return null;
    let cell = -1;
    for (let i = 0; i < W * H; i++) if (g[i] === UNKNOWN) { cell = i; break; }
    if (cell < 0) return null;
    for (const v of [FILLED, EMPTY]) {
      const g2 = g.slice(); g2[cell] = v;
      const s = visit(g2, [cell]);
      if (s) return s;
      if (out) return null;
    }
    return null;
  }
  const sol = visit(startGrid.slice(), []);
  return { solution: sol, work };
}

// solveBPDecimate: BP sweeps + batch decimation of the highest-confidence
// cells + tail DFS. startAttempt/maxAttempts: Pass 1 runs attempt 0 only,
// Pass 2 continues from attempt >= 1.
function solveBPDecimate(puzzle, rootGrid, maxCU, puzzleIdx, gammaFirst = false, startAttempt = 0, maxAttempts = Infinity) {
  const { width: W, height: H } = puzzle;
  let cu = 0;
  const CONFIGS = gammaFirst ? [
    { damp: 0.45, gamma: 1.00, noise: 0.00 },
    { damp: 0.40, gamma: 1.00, noise: 0.10 },
    { damp: 0.45, gamma: 0.75, noise: 0.00 },
    { damp: 0.45, gamma: 0.75, noise: 0.06 },
    { damp: 0.35, gamma: 0.85, noise: 0.12 },
  ] : [
    { damp: 0.45, gamma: 0.75, noise: 0.00 },
    { damp: 0.45, gamma: 0.75, noise: 0.06 },
    { damp: 0.35, gamma: 0.85, noise: 0.12 },
    { damp: 0.50, gamma: 0.65, noise: 0.18 },
    { damp: 0.40, gamma: 1.00, noise: 0.10 },
  ];
  const rowLine = new Int8Array(W), rowIn = new Float64Array(W), rowOut = new Float64Array(W), rowPost = new Float64Array(W);
  const colLine = new Int8Array(H), colIn = new Float64Array(H), colOut = new Float64Array(H), colPost = new Float64Array(H);
  const cand = new Int8Array(W * H);
  const batchCell = new Int32Array(W * H);
  const batchConf = new Float64Array(W * H);
  const batchPost = new Float64Array(W * H);
  const batchIdx = new Int32Array(W * H);
  const SWEEPS0 = 30, SWEEPSN = 5;

  for (let attempt = startAttempt, tries = 0; cu < maxCU && tries < maxAttempts; attempt++, tries++) {
    const cfg = CONFIGS[attempt < 5 ? attempt : (1 + (attempt % 4))];
    const rng = mulberry32((0x9E3779B9 ^ (puzzleIdx * 10007 + attempt * 7919)) >>> 0);
    const grid = rootGrid.slice();
    const mR2C = new Float64Array(W * H);
    const mC2R = new Float64Array(W * H);
    for (let i = 0; i < W * H; i++) {
      if (grid[i] === FILLED) { mR2C[i] = 1 - EPS; mC2R[i] = 1 - EPS; }
      else if (grid[i] === EMPTY) { mR2C[i] = EPS; mC2R[i] = EPS; }
      else {
        const n1 = cfg.noise === 0 ? 0 : (rng() - 0.5) * cfg.noise;
        const n2 = cfg.noise === 0 ? 0 : (rng() - 0.5) * cfg.noise;
        mR2C[i] = clamp(0.5 + n1, EPS, 1 - EPS);
        mC2R[i] = clamp(0.5 + n2, EPS, 1 - EPS);
      }
    }
    let step = 0;
    let attemptDone = false;
    while (cu < maxCU && !attemptDone) {
      const sweeps = step === 0 ? SWEEPS0 : SWEEPSN;
      let contradiction = false;
      for (let sw = 0; sw < sweeps && !contradiction && cu < maxCU; sw++) {
        let maxDelta = 0;
        for (let y = 0; y < H; y++) {
          for (let x = 0; x < W; x++) { rowLine[x] = grid[y * W + x]; rowIn[x] = mC2R[y * W + x]; }
          cu += 0.25;
          if (!bpLine(rowLine, W, puzzle.rows[y], rowIn, rowOut, rowPost, cfg.gamma)) { contradiction = true; break; }
          for (let x = 0; x < W; x++) {
            const idx = y * W + x;
            const nv = (1 - cfg.damp) * mR2C[idx] + cfg.damp * rowOut[x];
            const d = Math.abs(nv - mR2C[idx]);
            if (d > maxDelta) maxDelta = d;
            mR2C[idx] = nv;
          }
        }
        if (contradiction || cu >= maxCU) break;
        for (let x = 0; x < W; x++) {
          for (let y = 0; y < H; y++) { colLine[y] = grid[y * W + x]; colIn[y] = mR2C[y * W + x]; }
          cu += 0.25;
          if (!bpLine(colLine, H, puzzle.cols[x], colIn, colOut, colPost, cfg.gamma)) { contradiction = true; break; }
          for (let y = 0; y < H; y++) {
            const idx = y * W + x;
            const nv = (1 - cfg.damp) * mC2R[idx] + cfg.damp * colOut[y];
            const d = Math.abs(nv - mC2R[idx]);
            if (d > maxDelta) maxDelta = d;
            mC2R[idx] = nv;
          }
        }
        if (contradiction || cu >= maxCU) break;
        for (let i = 0; i < W * H; i++) {
          if (grid[i] !== UNKNOWN) cand[i] = grid[i];
          else {
            const p1 = mR2C[i] * mC2R[i];
            const p0 = (1 - mR2C[i]) * (1 - mC2R[i]);
            cand[i] = p1 >= p0 ? FILLED : EMPTY;
          }
        }
        if (verify(puzzle, cand)) return { solution: cand, cuUsed: cu, attempt };
        if (maxDelta < 1e-4) break;
      }
      if (contradiction || cu >= maxCU) break;
      let unknowns = 0;
      for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) unknowns++;
      if (unknowns === 0) {
        if (verify(puzzle, grid)) return { solution: grid, cuUsed: cu, attempt };
        break;
      }
      if (unknowns <= 220) {
        const tailCap = Math.min(12000, Math.floor(maxCU - cu));
        const res = tailDFS(puzzle, grid, tailCap);
        cu += res.work;
        if (res.solution !== null && verify(puzzle, res.solution)) return { solution: res.solution, cuUsed: cu, attempt };
        break;
      }
      // Decimation: UNKNOWN candidates ordered by decreasing confidence
      // (index tie-break).
      let nTop = 0;
      for (let i = 0; i < W * H; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const a = mR2C[i] * mC2R[i], b = (1 - mR2C[i]) * (1 - mC2R[i]);
        const p = a / (a + b);
        const conf = Math.abs(p - 0.5);
        candConf[i] = conf; candPost[i] = p;
        if (nTop < 5) {
          let j = nTop++;
          while (j > 0 && (conf > topConfA[j - 1] || (conf === topConfA[j - 1] && i < topCell[j - 1]))) {
            topCell[j] = topCell[j - 1]; topConfA[j] = topConfA[j - 1]; topPostA[j] = topPostA[j - 1];
            j--;
          }
          topCell[j] = i; topConfA[j] = conf; topPostA[j] = p;
        } else if (conf > topConfA[4] || (conf === topConfA[4] && i < topCell[4])) {
          let j = 4;
          while (j > 0 && (conf > topConfA[j - 1] || (conf === topConfA[j - 1] && i < topCell[j - 1]))) {
            topCell[j] = topCell[j - 1]; topConfA[j] = topConfA[j - 1]; topPostA[j] = topPostA[j - 1];
            j--;
          }
          topCell[j] = i; topConfA[j] = conf; topPostA[j] = p;
        }
      }
      const topConf = topConfA[0];
      let chosen = [], snapshot = null, chosenVal = FILLED, chosenCell = -1;
      if (topConf >= 0.495) {
        const targetB = clamp(Math.floor(unknowns * 0.015), 1, 20);
        let nBatch = 0;
        for (let i = 0; i < W * H; i++) {
          if (grid[i] !== UNKNOWN || candConf[i] < 0.495) continue;
          batchCell[nBatch] = i; batchConf[nBatch] = candConf[i]; batchPost[nBatch] = candPost[i]; batchIdx[nBatch] = nBatch; nBatch++;
        }
        const sub = batchIdx.subarray(0, nBatch);
        sub.sort((x, y) => (batchConf[y] - batchConf[x]) || (batchCell[x] - batchCell[y]));
        const usedR = new Set(), usedC = new Set();
        for (let t = 0; t < nBatch; t++) {
          if (chosen.length >= targetB) break;
          const k = sub[t], cell = batchCell[k];
          const y = (cell / W) | 0, x = cell % W;
          if (usedR.has(y) || usedC.has(x)) continue;
          usedR.add(y); usedC.add(x);
          chosen.push({ cell, val: batchPost[k] >= 0.5 ? FILLED : EMPTY });
        }
      } else {
        const pickIdx = attempt === 0 ? 0 : Math.floor(rng() * Math.min(5, nTop));
        const cell = topCell[pickIdx];
        chosen = [{ cell, val: topPostA[pickIdx] >= 0.5 ? FILLED : EMPTY }];
        snapshot = grid.slice();
        chosenCell = cell; chosenVal = chosen[0].val;
      }
      const changed = [];
      for (const ch of chosen) { grid[ch.cell] = ch.val; changed.push(ch.cell); }
      const dr = new Uint8Array(H), dc = new Uint8Array(W);
      for (const c of changed) { dr[(c / W) | 0] = 1; dc[c % W] = 1; }
      let r = lineSolve(puzzle, grid, Math.floor(maxCU - cu), dr, dc);
      cu += r.work;
      if (r.status === 'solved') return { solution: grid, cuUsed: cu, attempt };
      if (r.status === 'contradiction') {
        if (snapshot !== null && cu < maxCU) {
          for (let i = 0; i < W * H; i++) grid[i] = snapshot[i];
          const flippedVal = chosenVal === FILLED ? EMPTY : FILLED;
          grid[chosenCell] = flippedVal;
          const dr2 = new Uint8Array(H), dc2 = new Uint8Array(W);
          dr2[(chosenCell / W) | 0] = 1; dc2[chosenCell % W] = 1;
          const r2 = lineSolve(puzzle, grid, Math.floor(maxCU - cu), dr2, dc2);
          cu += r2.work;
          if (r2.status === 'solved') return { solution: grid, cuUsed: cu, attempt };
          if (r2.status === 'contradiction') break;
          mR2C[chosenCell] = flippedVal === FILLED ? 1 - EPS : EPS;
          mC2R[chosenCell] = mR2C[chosenCell];
        } else break;
      } else {
        for (let i = 0; i < W * H; i++) {
          if (grid[i] === FILLED) { mR2C[i] = 1 - EPS; mC2R[i] = 1 - EPS; }
          else if (grid[i] === EMPTY) { mR2C[i] = EPS; mC2R[i] = EPS; }
        }
      }
      step++;
    }
  }
  return { solution: null, cuUsed: cu, attempt: -1 };
}

// ================= Repair: Long-Sweep + Erasure Repair + Smart Tail DFS =================
// Full-line clue check (O(L), 0 CU) — REQUIRED FIX for the Neon #487 bug:
// propagateInc MUST check dirty lines that are already full (u === 0) with
// lineValid and return 'contradiction' when they violate the clue; without
// this, a full-but-violating line slips through until verify() at the leaf
// and the DFS dives blindly.
function lineValid(line, clue) {
  let k = 0, run = 0;
  for (let i = 0; i < line.length; i++) {
    if (line[i] === FILLED) run++;
    else if (run > 0) { if (k >= clue.length || clue[k] !== run) return false; k++; run = 0; }
  }
  if (run > 0) { if (k >= clue.length || clue[k] !== run) return false; k++; }
  return k === clue.length;
}

// Pure long-sweep BP (no decimation): returns cand + conf.
function longSweep(puzzle, rootGrid, sweeps = 95, damp = 0.35, gamma = 1.0) {
  const { width: W, height: H } = puzzle;
  const grid = rootGrid.slice();
  const mR2C = new Float64Array(W * H);
  const mC2R = new Float64Array(W * H);
  for (let i = 0; i < W * H; i++) {
    if (grid[i] === FILLED) { mR2C[i] = 1 - EPS; mC2R[i] = 1 - EPS; }
    else if (grid[i] === EMPTY) { mR2C[i] = EPS; mC2R[i] = EPS; }
    else { mR2C[i] = 0.5; mC2R[i] = 0.5; }
  }
  const rowLine = new Int8Array(W), rowIn = new Float64Array(W), rowOut = new Float64Array(W), rowPost = new Float64Array(W);
  const colLine = new Int8Array(H), colIn = new Float64Array(H), colOut = new Float64Array(H), colPost = new Float64Array(H);
  const cand = new Int8Array(W * H);
  const conf = new Float64Array(W * H);
  let cu = 0;
  for (let sw = 0; sw < sweeps; sw++) {
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) { rowLine[x] = grid[y * W + x]; rowIn[x] = mC2R[y * W + x]; }
      cu += 0.25;
      if (!bpLine(rowLine, W, puzzle.rows[y], rowIn, rowOut, rowPost, gamma)) return { cand: null, conf, cu, contradiction: true };
      for (let x = 0; x < W; x++) {
        const idx = y * W + x;
        mR2C[idx] = (1 - damp) * mR2C[idx] + damp * rowOut[x];
      }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) { colLine[y] = grid[y * W + x]; colIn[y] = mR2C[y * W + x]; }
      cu += 0.25;
      if (!bpLine(colLine, H, puzzle.cols[x], colIn, colOut, colPost, gamma)) return { cand: null, conf, cu, contradiction: true };
      for (let y = 0; y < H; y++) {
        const idx = y * W + x;
        mC2R[idx] = (1 - damp) * mC2R[idx] + damp * colOut[y];
      }
    }
    for (let i = 0; i < W * H; i++) {
      if (grid[i] !== UNKNOWN) cand[i] = grid[i];
      else {
        const p1 = mR2C[i] * mC2R[i];
        const p0 = (1 - mR2C[i]) * (1 - mC2R[i]);
        const p = p1 / (p1 + p0);
        cand[i] = p >= 0.5 ? FILLED : EMPTY;
        conf[i] = Math.abs(p - 0.5);
      }
    }
    if (verify(puzzle, cand)) return { cand, conf, cu, solved: true, mR2C, mC2R };
  }
  return { cand, conf, cu, solved: false, mR2C, mC2R };
}

// Smart Tail DFS: MRV (line with fewest UNKNOWN cells), most-confident cell
// on that line, branch on cand[cell] first.
function smartTailDFS(puzzle, startGrid, cand, confArr, maxWork) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowBuf = new Int8Array(W), rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H), colOut = new Int8Array(H);
  let work = 0, out = false;

  function propagateInc(g, dr, dc) {
    for (let more = true; more; ) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!dr[y]) continue;
        dr[y] = 0;
        let u = 0;
        for (let x = 0; x < W; x++) { const v = g[y * W + x]; rowBuf[x] = v; if (v === UNKNOWN) u++; }
        if (u === 0) { if (!lineValid(rowBuf, rows[y])) return 'contradiction'; continue; }
        if (++work > maxWork) { out = true; return 'stuck'; }
        if (!solveLine(rowBuf, rows[y], rowOut)) return 'contradiction';
        for (let x = 0; x < W; x++) if (rowOut[x] !== rowBuf[x]) { g[y * W + x] = rowOut[x]; dc[x] = 1; more = true; }
      }
      for (let x = 0; x < W; x++) {
        if (!dc[x]) continue;
        dc[x] = 0;
        let u = 0;
        for (let y = 0; y < H; y++) { const v = g[y * W + x]; colBuf[y] = v; if (v === UNKNOWN) u++; }
        if (u === 0) { if (!lineValid(colBuf, cols[x])) return 'contradiction'; continue; }
        if (++work > maxWork) { out = true; return 'stuck'; }
        if (!solveLine(colBuf, cols[x], colOut)) return 'contradiction';
        for (let y = 0; y < H; y++) if (colOut[y] !== colBuf[y]) { g[y * W + x] = colOut[y]; dr[y] = 1; more = true; }
      }
    }
    for (let i = 0; i < W * H; i++) if (g[i] === UNKNOWN) return 'stuck';
    return verify(puzzle, g) ? 'solved' : 'contradiction';
  }

  function pickBranchCell(g) {
    let bestDir = -1, bestIdx = -1, bestU = Infinity;
    for (let y = 0; y < H; y++) {
      let u = 0;
      for (let x = 0; x < W; x++) if (g[y * W + x] === UNKNOWN) u++;
      if (u > 0 && u < bestU) { bestU = u; bestDir = 0; bestIdx = y; if (u === 1) break; }
    }
    if (bestU > 1) {
      for (let x = 0; x < W; x++) {
        let u = 0;
        for (let y = 0; y < H; y++) if (g[y * W + x] === UNKNOWN) u++;
        if (u > 0 && u < bestU) { bestU = u; bestDir = 1; bestIdx = x; if (u === 1) break; }
      }
    }
    if (bestDir < 0) return -1;
    let cell = -1, bestConf = -1;
    if (bestDir === 0) {
      for (let x = 0; x < W; x++) {
        const i = bestIdx * W + x;
        if (g[i] === UNKNOWN && confArr[i] > bestConf) { bestConf = confArr[i]; cell = i; }
      }
    } else {
      for (let y = 0; y < H; y++) {
        const i = y * W + bestIdx;
        if (g[i] === UNKNOWN && confArr[i] > bestConf) { bestConf = confArr[i]; cell = i; }
      }
    }
    return cell;
  }

  function visit(g, changedCell) {
    if (out) return null;
    const dr = new Uint8Array(H), dc = new Uint8Array(W);
    if (changedCell >= 0) { dr[(changedCell / W) | 0] = 1; dc[changedCell % W] = 1; }
    else { dr.fill(1); dc.fill(1); }
    const st = propagateInc(g, dr, dc);
    if (out || st === 'contradiction') return null;
    if (st === 'solved') return g;
    const cell = pickBranchCell(g);
    if (cell < 0) return null;
    const pref = cand[cell] === EMPTY ? EMPTY : FILLED;
    const alt = pref === FILLED ? EMPTY : FILLED;
    for (const v of [pref, alt]) {
      const g2 = g.slice();
      g2[cell] = v;
      const s = visit(g2, cell);
      if (s) return s;
      if (out) return null;
    }
    return null;
  }

  const sol = visit(startGrid.slice(), -1);
  return { solution: sol, work };
}

// Conflict-Core Erasure Repair: erase all clue-violating rows/columns plus
// p% of the lowest-confidence cells (fractions [0.03, 0.15] — 0.08 DISCARDED),
// propagate with solveLine and conflict expansion (<=24x), then Smart Tail
// DFS when the remaining UNKNOWN count is <= 550. Erasure order: ascending
// confidence (original order).
function tryBPErasureRepair(puzzle, rootGrid, cand, confArr, maxBudget) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const badR = new Uint8Array(H), badC = new Uint8Array(W);
  let nBad = 0;
  for (let y = 0; y < H; y++) if (!same(lineClue(cand.subarray(y * W, (y + 1) * W)), rows[y])) { badR[y] = 1; nBad++; }
  for (let x = 0; x < W; x++) {
    const col = new Int8Array(H);
    for (let y = 0; y < H; y++) col[y] = cand[y * W + x];
    if (!same(lineClue(col), cols[x])) { badC[x] = 1; nBad++; }
  }
  if (nBad > 35) return { solution: null, work: 0, nBad, skipped: true };

  const order = Array.from({ length: W * H }, (_, i) => i)
    .filter((i) => rootGrid[i] === UNKNOWN)
    .sort((a, b) => (confArr[a] - confArr[b]) || (a - b));

  let usedWork = 0;
  const rowBuf = new Int8Array(W), rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H), colOut = new Int8Array(H);

  for (const extraFrac of [0.03, 0.15]) {
    if (usedWork >= maxBudget) break;
    const erR = badR.slice(), erC = badC.slice();
    const extraK = Math.floor(order.length * extraFrac);

    for (let exp = 0; exp < 24 && usedWork < maxBudget; exp++) {
      const g = cand.slice();
      for (let y = 0; y < H; y++) if (erR[y]) {
        for (let x = 0; x < W; x++) if (rootGrid[y * W + x] === UNKNOWN) g[y * W + x] = UNKNOWN;
      }
      for (let x = 0; x < W; x++) if (erC[x]) {
        for (let y = 0; y < H; y++) if (rootGrid[y * W + x] === UNKNOWN) g[y * W + x] = UNKNOWN;
      }
      for (let t = 0; t < extraK; t++) g[order[t]] = UNKNOWN;

      const dr = new Uint8Array(H).fill(1), dc = new Uint8Array(W).fill(1);
      const srcLine = new Int16Array(W * H).fill(-1);
      let failDir = -1, failIdx = -1;
      for (let more = true; more && failDir < 0; ) {
        more = false;
        for (let y = 0; y < H; y++) {
          if (!dr[y]) continue;
          dr[y] = 0;
          let u = 0;
          for (let x = 0; x < W; x++) { rowBuf[x] = g[y * W + x]; if (rowBuf[x] === UNKNOWN) u++; }
          if (++usedWork > maxBudget) break;
          if (!solveLine(rowBuf, rows[y], rowOut)) { failDir = 0; failIdx = y; break; }
          if (u === 0) continue;
          for (let x = 0; x < W; x++) if (rowOut[x] !== rowBuf[x]) {
            g[y * W + x] = rowOut[x]; srcLine[y * W + x] = y; dc[x] = 1; more = true;
          }
        }
        if (failDir >= 0 || usedWork > maxBudget) break;
        for (let x = 0; x < W; x++) {
          if (!dc[x]) continue;
          dc[x] = 0;
          let u = 0;
          for (let y = 0; y < H; y++) { colBuf[y] = g[y * W + x]; if (colBuf[y] === UNKNOWN) u++; }
          if (++usedWork > maxBudget) break;
          if (!solveLine(colBuf, cols[x], colOut)) { failDir = 1; failIdx = x; break; }
          if (u === 0) continue;
          for (let y = 0; y < H; y++) if (colOut[y] !== colBuf[y]) {
            g[y * W + x] = colOut[y]; srcLine[y * W + x] = x; dr[y] = 1; more = true;
          }
        }
      }
      if (usedWork > maxBudget) break;

      if (failDir === 0) {
        if (!erR[failIdx]) { erR[failIdx] = 1; continue; }
        let added = 0;
        for (let x = 0; x < W; x++) {
          const sx = srcLine[failIdx * W + x];
          if (sx >= 0 && !erC[x]) { erC[x] = 1; added++; }
        }
        if (added === 0) break;
        continue;
      }
      if (failDir === 1) {
        if (!erC[failIdx]) { erC[failIdx] = 1; continue; }
        let added = 0;
        for (let y = 0; y < H; y++) {
          const sy = srcLine[y * W + failIdx];
          if (sy >= 0 && !erR[y]) { erR[y] = 1; added++; }
        }
        if (added === 0) break;
        continue;
      }

      let remU = 0;
      for (let i = 0; i < W * H; i++) if (g[i] === UNKNOWN) remU++;
      if (remU === 0 && verify(puzzle, g)) return { solution: g, work: usedWork, nBad, remU };
      if (remU <= 550) {
        const dfsCap = Math.min(REPAIR_DFS_CAP, maxBudget - usedWork);
        const r = smartTailDFS(puzzle, g, cand, confArr, dfsCap);
        usedWork += r.work;
        if (r.solution && verify(puzzle, r.solution)) return { solution: r.solution, work: usedWork, nBad, remU };
      }
      break;
    }
  }
  return { solution: null, work: usedWork, nBad, skipped: false };
}

// ================= Orchestration (DESIGN.md §5, v3.1) =================
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({
  id,
  puzzle: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')),
}));

// FALLBACK FIRST (required): write valid all-'.' grids for all 10 puzzles
// BEFORE the solver runs — a crash mid-run must never leave a puzzle
// without a valid file.
for (const { id, puzzle } of puzzles) {
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, new Int8Array(puzzle.width * puzzle.height)));
}

let cuUsed = 0, solved = 0;
const lines = [];
const out = {};

function writeSolution(id, puzzle, sol) {
  // Overwrite only when the solution passes full verify().
  if (sol !== null && verify(puzzle, sol)) {
    writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, sol));
    out[id] = sol;
    return true;
  }
  return false;
}

// Small-medium stage (id order): incremental DFS, BP-Decimation fallback.
for (const { id, puzzle } of puzzles) {
  const { width: W, height: H } = puzzle;
  if (W * H > 2500) continue;
  let sol = null, cu = 0, how = '';
  const r = solveDFS(puzzle, DFS_CAP_SMALL);
  sol = r.solution; cu = r.work; how = 'dfs';
  if (!sol) {
    const root = new Int8Array(W * H).fill(UNKNOWN);
    const r0 = lineSolve(puzzle, root, 5000);
    cu += r0.work;
    const rb = solveBPDecimate(puzzle, root, Math.min(PER_LARGE, Math.max(0, GLOBAL_BUDGET - cuUsed - cu)), ids.indexOf(id));
    sol = rb.solution; cu += rb.cuUsed; how = 'dfs+bp';
  }
  cuUsed += cu;
  const ok = writeSolution(id, puzzle, sol);
  if (ok) solved++;
  lines.push(`${id} ${W}x${H} ${how} solved=${ok} cu=${Math.round(cu)}`);
}

// Large puzzles: collect first (id order), root lineSolve(5000) — NO probe.
const bigs = puzzles.filter(({ puzzle }) => puzzle.width * puzzle.height > 2500);
const roots = bigs.map(({ puzzle }) => {
  const root = new Int8Array(puzzle.width * puzzle.height).fill(UNKNOWN);
  const r0 = lineSolve(puzzle, root, 5000);
  cuUsed += r0.work;
  return { root, rootWork: r0.work };
});
const cuBig = new Array(bigs.length).fill(0);
const solvedBig = new Array(bigs.length).fill(false);

// Pass R — Repair first: 95x long-sweep + erasure repair.
for (let b = 0; b < bigs.length; b++) {
  const { id, puzzle } = bigs[b];
  if (GLOBAL_BUDGET - cuUsed < 3500) {
    lines.push(`${id} ${puzzle.width}x${puzzle.height} bp-r SKIP remaining=${Math.round(GLOBAL_BUDGET - cuUsed)}`);
    continue;
  }
  const sw = longSweep(puzzle, roots[b].root, 95, 0.35, 1.0);
  cuBig[b] += sw.cu; cuUsed += sw.cu;
  if (sw.solved) {
    const ok = writeSolution(id, puzzle, sw.cand);
    if (ok) { solved++; solvedBig[b] = true; }
    lines.push(`${id} ${puzzle.width}x${puzzle.height} bp-r SWEEP-SOLVED cu=${Math.round(sw.cu)}`);
    continue;
  }
  if (!sw.cand) {
    lines.push(`${id} ${puzzle.width}x${puzzle.height} bp-r KONTRADIKSI cu=${Math.round(sw.cu)}`);
    continue;
  }
  const r = tryBPErasureRepair(puzzle, roots[b].root, sw.cand, sw.conf, Math.min(REPAIR_CAP, Math.max(0, GLOBAL_BUDGET - cuUsed)));
  cuBig[b] += r.work; cuUsed += r.work;
  const ok = writeSolution(id, puzzle, r.solution);
  if (ok) { solved++; solvedBig[b] = true; }
  lines.push(`${id} ${puzzle.width}x${puzzle.height} bp-r solved=${ok} cu=${Math.round(sw.cu + r.work)} nBad=${r.nBad}`);
}

// Pass 1 — attempt 0 for every not-yet-solved large puzzle.
for (let b = 0; b < bigs.length; b++) {
  if (solvedBig[b]) continue;
  const { id, puzzle } = bigs[b];
  const mLeft = bigs.length - b;
  const cap1 = Math.min(48000, Math.max(0, Math.floor((GLOBAL_BUDGET - cuUsed) / mLeft)));
  const r = solveBPDecimate(puzzle, roots[b].root, cap1, ids.indexOf(id), false, 0, 1);
  cuBig[b] = r.cuUsed; cuUsed += r.cuUsed;
  const ok = writeSolution(id, puzzle, r.solution);
  if (ok) { solved++; solvedBig[b] = true; }
  lines.push(`${id} ${puzzle.width}x${puzzle.height} bp-p1 solved=${ok} cu=${Math.round(r.cuUsed)} cap1=${cap1}`);
}

// Pass 2 — greedy continuation attempt >= 1 for the remaining ones.
for (let b = 0; b < bigs.length; b++) {
  if (solvedBig[b]) continue;
  const { id, puzzle } = bigs[b];
  const cap2 = Math.min(PER_LARGE - cuBig[b], Math.max(0, GLOBAL_BUDGET - cuUsed));
  if (cap2 < 1500) {
    lines.push(`${id} ${puzzle.width}x${puzzle.height} bp-p2 SKIP cap2=${cap2}`);
    continue;
  }
  const r = solveBPDecimate(puzzle, roots[b].root, cap2, ids.indexOf(id), false, 1, Infinity);
  cuBig[b] += r.cuUsed; cuUsed += r.cuUsed;
  const ok = writeSolution(id, puzzle, r.solution);
  if (ok) { solved++; solvedBig[b] = true; }
  lines.push(`${id} ${puzzle.width}x${puzzle.height} bp-p2 solved=${ok} cu=${Math.round(r.cuUsed)} cap2=${cap2}`);
}

console.log(lines.join('\n'));
console.log(`TOTAL: ${solved}/10 score=${solved * 100000} cu=${Math.round(cuUsed)}`);
