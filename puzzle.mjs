// Reading puzzle.txt (generator/subject/generate.mjs's header) and writing solution.txt, for the kit's solvers.
import { makePuzzle, FILLED } from './nonogram.mjs';

/** The puzzle puzzle.txt's text holds. */
export function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return makePuzzle(width, height, rows, cols);
}

/** solution.txt's text for a grid: a line a row, '#' filled and '.' anything else. */
export function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}
