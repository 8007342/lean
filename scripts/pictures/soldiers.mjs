// Pictures for the cards about Conway's soldiers (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// The armies and the moves are read from lean/LeanBoard/Soldiers/Moves.lean and played here, move by move.
// Each type gives [width, height, text alternative, drawing, caption]. The drawing of a game is a list of boards (draw() in base.mjs).
import { and, refuse, text, upTo } from './base.mjs';
import { arrow, need } from './spin.mjs';
import { read } from '../site-lib.mjs';

const WAYS = '((dx, dy) = (1, 0) ∨ (dx, dy) = (-1, 0) ∨ (dx, dy) = (0, 1) ∨ (dx, dy) = (0, -1))', ALLOWED = '(x, y) ∈ A ∧ (x + dx, y + dy) ∈ A ∧ (x + 2 * dx, y + 2 * dy) ∉ A', AFTER = 'B = insert (x + 2 * dx, y + 2 * dy) ((A.erase (x, y)).erase (x + dx, y + dy))';
const START = 'A.card = m ∧ (∀ p ∈ A, p.2 ≤ 0)', GOAL = 'Relation.ReflTransGen Jump A B ∧ ∃ p ∈ B, p.2 = n', NEVER = '∀ m n, 5 ≤ n → ¬ CanReach m n';
export const DIRECTIONS = [[1, 0], [-1, 0], [0, 1], [0, -1]];
const has = (A, [x, y]) => A.some(([a, b]) => a === x && b === y), minus = (v) => String(v).replace('-', '−'), name = (p) => `(${p.map(minus).join(', ')})`;
/** One move, if the rules allow it; else null. The same conditions as `Jump` in Defs/Soldiers.lean. */
export function play(A, [x, y, dx, dy]) {
  const over = [x + dx, y + dy], to = [x + 2 * dx, y + 2 * dy];
  if (!has(DIRECTIONS, [dx, dy]) || !has(A, [x, y]) || !has(A, over) || has(A, to)) return null;
  return [...A.filter((p) => !has([[x, y], over], p)), to];
}
/** The army and the moves of a game in Moves.lean: a named pair of definitions, or the two lists inside a theorem. */
export function game(which) {
  const s = read('lean/LeanBoard/Soldiers/Moves.lean'), numbers = (t, n) => { const v = (t.match(/-?\d+/g) ?? []).map(Number); return upTo(v.length / n).map((i) => v.slice(n * i, n * i + n)); };
  const from = which === 'twenty' ? s.slice(s.indexOf('def twenty')) : s.slice(s.indexOf(`theorem ${which} `)), army = numbers(from.match(/\{([^}]*)\}/)[1], 2), moves = numbers((which === 'twenty' ? s.slice(s.indexOf('def nineteenMoves')) : from).match(/\[([^\]]*)\]/)[1], 4);
  const boards = [army]; for (const m of moves) { const next = play(boards.at(-1), m); if (!next) refuse('game')(`the rules forbid the move ${m.join(', ')}`); boards.push(next); }
  return { army, moves, boards };
}

const W = 20; // the side of a square
/** A board: the squares [x0, x1] × [y0, y1] with the corner at (left, top). X and Y give the middle of a square. */
const sheet = (x0, x1, y0, y1, left, top, w = W) => { const n = x1 - x0 + 1, m = y1 - y0 + 1; return { X: (x) => left + w * (x - x0) + w / 2, Y: (y) => top + w * (y1 - y) + w / 2, w, grid: `<path class="off" d="${upTo(m + 1).map((i) => `M${left} ${top + i * w}h${n * w}`).join('')}${upTo(n + 1).map((i) => `M${left + i * w} ${top}v${m * w}`).join('')}"/>`, line: `<path class="line strong" d="M${left} ${top + w * y1}h${n * w}"/>` }; };
const pegs = (s, A) => `<path class="pegs" d="${A.map(([x, y]) => `M${s.X(x)} ${s.Y(y)}h0`).join('')}"/>`;
const landed = (s, [x, y]) => `<circle class="hit" cx="${s.X(x)}" cy="${s.Y(y)}" r="7"/>`;
const left = (s, [x, y]) => `<circle class="out" cx="${s.X(x)}" cy="${s.Y(y)}" r="6"/>`;
const taken = (s, [x, y]) => `<path class="line" d="M${s.X(x) - 5} ${s.Y(y) - 5}l10 10M${s.X(x) - 5} ${s.Y(y) + 5}l10 -10"/>`;

function fourways(_, lean) {
  need('fourways', lean, WAYS); const s = sheet(-2, 2, -2, 2, 95, 10, 26);
  return [320, 150, 'A peg in the middle, with a neighbour to the right, to the left, above and below. Four arrows lead over these neighbours to the four squares behind them.', s.grid + pegs(s, [[0, 0], ...DIRECTIONS]) + DIRECTIONS.map(([x, y]) => arrow([s.X(x * 1.3), s.Y(y * 1.3)], [s.X(2 * x), s.Y(2 * y)], 'line thick')).join(''),
    'The four directions for the peg in the middle: right, left, up and down. Each arrow ends where the peg would land.'];
}
const row3 = (left0, top) => sheet(0, 2, 0, 0, left0, top, 32);
function nojump(_, lean) {
  need('nojump', lean, ALLOWED); const cases = [['allowed', [[0, 0], [1, 0]]], ['empty between', [[0, 0]]], ['no free place', [[0, 0], [1, 0], [2, 0]]]]; if (cases.map(([, A]) => Boolean(play(A, [0, 0, 1, 0]))).join() !== 'true,false,false') refuse('nojump')('only the first may be a move');
  return [320, 86, 'Three rows of three squares. First: peg, peg, empty. Second: peg, empty, empty. Third: three pegs.', cases.map(([label, A], i) => { const s = row3(6 + 106 * i, 12); return s.grid + pegs(s, A) + text(54 + 106 * i, 66, label, i ? '' : 'num'); }).join(''),
    'May the left peg jump to the right? Only in the first row. In the second there is nothing to jump over. In the third the last square is not empty.'];
}
function onejump(_, lean) {
  need('onejump', lean, AFTER); const A = [[0, 0], [1, 0]], B = play(A, [0, 0, 1, 0]), a = row3(20, 24), b = row3(204, 24);
  return [320, 86, 'Before the jump: peg, peg, empty. After it: empty, empty, peg.', a.grid + pegs(a, A) + arrow([140, 40], [180, 40], 'line thick') + b.grid + left(b, [0, 0]) + taken(b, [1, 0]) + landed(b, B[0]) + text(68, 16, `before: ${A.length} pegs`, 'num') + text(252, 16, `after: ${B.length} peg`, 'num') + text(252, 76, 'empty, empty, peg'),
    'One jump to the right. The left peg has gone from its square, and the peg in the middle is taken away. The ring shows where the left one has landed.'];
}
function army(_, lean) {
  need('army', lean, START); const { army: A } = game('twenty'), ys = A.map((p) => p[1]), y0 = Math.min(...ys), s = sheet(-5, 3, y0, 2, 80, 10, 22);
  return [320, 26 + 22 * (3 - y0), `An army of ${A.length} pegs on the rows 0 to ${minus(y0)}. A thick line runs between row 0 and row 1.`, s.grid + s.line + pegs(s, A) + upTo(3 - y0).map((i) => text(70, s.Y(2 - i) + 5, `row ${minus(2 - i)}`, '', 'end')).join(''),
    `An example with m = ${A.length}. The thick line lies between row 0 and row 1. All pegs start on row 0 or below it.`];
}
const GAMES = { twenty: ['CanReach 20 4', 4], row_two: [GOAL, 2] };
function gameStrip(p, lean) {
  if (!GAMES[p.show]) refuse('game')(`show must be one of ${Object.keys(GAMES).join(', ')}`); const [about, row] = GAMES[p.show]; need('game', lean, about);
  const { army: A, moves, boards } = game(p.show), seen = boards.flat(), [x0, x1, y0] = [Math.min(...seen.map((q) => q[0])), Math.max(...seen.map((q) => q[0])), Math.min(...seen.map((q) => q[1]))], end = boards.at(-1);
  if (end.length !== 1 || end[0][1] !== row || Math.max(...A.map((q) => q[1])) > 0) refuse('game')('one peg must be left, on the right row'); const s = sheet(x0, x1, y0, row, 26, 26), w = Math.max(32 + W * (x1 - x0 + 1), 172), pegsLeft = (n) => `${n} ${n === 1 ? 'peg' : 'pegs'}`;
  return [w, 32 + W * (row - y0 + 1), `The game, from left to right: the start with ${pegsLeft(A.length)}, and then a board after each of the ${moves.length} moves.`, boards.map((B, i) => {
    const m = moves[i - 1], head = i ? `move ${i}: ${pegsLeft(B.length)}` : `start: ${pegsLeft(B.length)}`, q = m && [0, 1, 2].map((j) => [m[0] + j * m[2], m[1] + j * m[3]]);
    return [m ? `Move ${i}: from ${name(q[0])} over ${name(q[1])} to ${name(q[2])}. ${pegsLeft(B.length)} left.` : `The start: ${A.map(name).join(', ')}.`, s.grid + s.line + pegs(s, B.filter((x) => !q || !has([q[2]], x))) + (m ? left(s, q[0]) + taken(s, q[1]) + landed(s, q[2]) : '') + text(2, 14, head, 'num', 'start') + text(20, s.Y(0) + 5, '0', '', 'end') + text(20, s.Y(row) + 5, String(row), '', 'end')];
  }), `${moves.length} moves with ${A.length} pegs. Follow the boards from left to right. The ring shows the peg that has just landed. The dashed circle is where it came from, and the cross is the peg it jumped over.`];
}
/** The steps from a square to the chosen one, and the weight, as in Weights.lean. */
export const G = 2 / (1 + Math.sqrt(5)), TARGET = [0, 5], steps = ([x, y]) => Math.abs(x - TARGET[0]) + Math.abs(y - TARGET[1]), weight = (p) => G ** steps(p);
const up = '⁰¹²³⁴⁵⁶⁷⁸⁹', power = (n) => (n < 2 ? ['1', 'g'][n] : `g${up[n]}`);
function weighing(_, lean) {
  need('weighing', lean, NEVER); const s = sheet(-3, 3, 3, 6, 58, 10, 36), run = [[0, 3], [0, 4], [0, 5]], [a, b, c] = run.map(weight); if (Math.abs(a + b - c) > 1e-12) refuse('weighing')('this jump must cost nothing');
  return [320, 164, `Squares on the rows 3 to 6. The chosen square on row 5 has the weight 1. Its neighbours have the weight g, the next ones g², and so on.`, s.grid + [[run[2], 'hit'], [run[1], 'in'], [run[0], 'in']].map(([[x, y], cls]) => `<rect class="${cls}" x="${s.X(x) - 16}" y="${s.Y(y) - 16}" width="32" height="32" rx="4"/>`).join('') + [6, 5, 4, 3].flatMap((y) => [text(50, s.Y(y) + 5, `row ${y}`, '', 'end'), ...upTo(7).map((i) => text(s.X(i - 3), s.Y(y) + 5, power(steps([i - 3, y])), has(run, [i - 3, y]) ? 'num' : ''))]).join(''),
    `The idea of the proof. Each step away from the chosen square multiplies the weight by g, about ${b.toFixed(3)}. Two pegs, g² and g, become one with the weight 1. Since g² + g = 1, nothing is lost.`];
}
export const soldiers = Object.fromEntries(Object.entries({ fourways, nojump, onejump, army, game: gameStrip, weighing }).map(([k, draw]) => [k, { needs: k === 'game' ? ['show'] : [], draw }]));
