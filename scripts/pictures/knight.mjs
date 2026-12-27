// Pictures for the cards about the knight's tours (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// The tours are read from lean/LeanBoard/Knight/{Tour,Large}.lean, and each square and each move is tried again here.
// Each type gives [width, height, text alternative, drawing, caption]. A square is [row, column], counted from 0, and row 0 is drawn on top.
import { and, dot, lineTo, refuse, text, upTo } from './base.mjs';
import { arrow, need } from './spin.mjs';
import { read } from '../site-lib.mjs';

const MOVE = '(|(s.1 : ℤ) - t.1| = 1 ∧ |(s.2 : ℤ) - t.2| = 2) ∨ (|(s.1 : ℤ) - t.1| = 2 ∧ |(s.2 : ℤ) - t.2| = 1)', TOUR = '(∀ s ∈ L, s.1 < m ∧ s.2 < n) ∧ (∀ r < m, ∀ c < n, L.count (r, c) = 1) ∧ L.IsChain KnightMove';
const CLOSED = 'IsTour m n L ∧ ∃ first last, L.head? = some first ∧ L.getLast? = some last ∧ KnightMove last first', SMALL = '(m = 3 ∧ (n = 4 ∨ n = 6 ∨ n = 8))', WHICH = `(∀ m n, 1 ≤ m → m ≤ n → ((∃ L, IsClosedTour m n L) ↔ ¬ (Odd (m * n) ∨ m = 1 ∨ m = 2 ∨ m = 4 ∨ ${SMALL})))`;
const LARGE = '(∀ m n, 5 ≤ m → 5 ≤ n → ∃ L, IsTour m n L)', ENDS = 'Odd (m * n) → IsTour m n L → ∀ s, L.head? = some s ∨ L.getLast? = some s → Even (s.1 + s.2)';
const same = ([a, b], [c, d]) => a === c && b === d, name = ([r, c]) => `(${r}, ${c})`;
/** The three definitions of Defs/KnightTour.lean. */
export const knightMove = ([a, b], [c, d]) => { const x = Math.abs(a - c), y = Math.abs(b - d); return (x === 1 && y === 2) || (x === 2 && y === 1); };
export const squares = (m, n) => upTo(m).flatMap((r) => upTo(n).map((c) => [r, c]));
export const isTour = (m, n, L) => L.every(([r, c]) => r < m && c < n) && squares(m, n).every((s) => L.filter((t) => same(s, t)).length === 1) && L.every((s, i) => !i || knightMove(L[i - 1], s));
export const isClosed = (m, n, L) => isTour(m, n, L) && L.length > 0 && knightMove(L.at(-1), L[0]);
/** The answer of part 1, for 1 ≤ m ≤ n. */
export const hasClosed = (m, n) => !((m * n) % 2 || m === 1 || m === 2 || m === 4 || (m === 3 && [4, 6, 8].includes(n)));
/** A list of squares in a Lean file: that after `start`. */
function list(file, start) { const s = read(`lean/LeanBoard/Knight/${file}.lean`), at = s.indexOf(start), v = s.slice(at).match(/\[(\(\d+, \d+\)[^\]]*)\]/); if (at < 0 || !v) refuse('knight')(`“${start}” is not in ${file}.lean`); return [...v[1].matchAll(/\((\d+), (\d+)\)/g)].map((m) => [+m[1], +m[2]]); }
export const FIVE = () => list('Tour', 'def five :'), SIX = () => list('Tour', 'def six :');
/** A closed tour of Large.lean, which starts in the corner (0, 0). */
export const large = (which) => [[0, 0], ...list('Large', `theorem closed_${which} :`)];
/** Closed.glue: the left tour loses the step (1, p - 2), (3, p - 1), and the right one the step from its last square to its corner. */
export function glue(m, p, q, A, B) {
  const x = [1, p - 2], y = [3, p - 1], M = B.map(([r, c]) => [r, c + p]), i = A.findIndex((s, k) => k + 1 < A.length && ((same(s, x) && same(A[k + 1], y)) || (same(s, y) && same(A[k + 1], x)))); if (i < 0) refuse('gluing')('the left tour must have the step at the border');
  const T = [...A.slice(0, i + 1), ...(same(A[i], x) ? M : [...M].reverse()), ...A.slice(i + 1)]; if (!isClosed(m, p + q, T)) refuse('gluing')('the result must be a closed tour');
  return { T, out: [[x, y], [M.at(-1), M[0]]], into: [[x, M[0]], [y, M.at(-1)]] };
}
/** The pieces that are left if one takes away some squares: squares joined by moves belong together. */
export function parts(m, n, gone) { let left = squares(m, n).filter((s) => !gone.some((g) => same(g, s))); const out = []; while (left.length) { const p = [left[0]]; for (const s of p) for (const t of left) if (knightMove(s, t) && !p.some((x) => same(x, t))) p.push(t); out.push(p); left = left.filter((s) => !p.some((x) => same(x, s))); } return out.sort((a, b) => a.length - b.length); }

/** A board with m rows and n columns, its corner at (left, top), and w for the side of a square. X and Y give the middle of a square. */
const board = (m, n, left, top, w) => ({ X: (s) => left + w * s[1] + w / 2, Y: (s) => top + w * s[0] + w / 2, w, grid: `<path class="off" d="${upTo(m + 1).map((i) => `M${left} ${top + i * w}h${n * w}`).join('')}${upTo(n + 1).map((i) => `M${left + i * w} ${top}v${m * w}`).join('')}"/>`,
  box: ([r, c], cls, k = 0) => `<rect class="${cls}" x="${left + w * c + k}" y="${top + w * r + k}" width="${w - 2 * k}" height="${w - 2 * k}"/>` });
const at = (b, s) => [b.X(s), b.Y(s)], path = (b, L, cls = 'line thick') => lineTo(L.map((s) => at(b, s)), cls), dark = (b, m, n) => squares(m, n).filter(([r, c]) => (r + c) % 2 === 0).map((s) => b.box(s, 'pane')).join('');
const ends = (b, L) => dot(...at(b, L[0])) + `<circle class="pt" cx="${b.X(L.at(-1))}" cy="${b.Y(L.at(-1))}" r="5"/>`;
const steps = (L) => L.slice(1).map((s, i) => [L[i], s]), isStep = ([a, b], [c, d]) => (same(a, c) && same(b, d)) || (same(a, d) && same(b, c));

function jumps(_, lean) {
  need('jumps', lean, MOVE); const s = [2, 2], b = board(5, 5, 85, 10, 30), to = squares(5, 5).filter((t) => knightMove(s, t)); if (to.length !== 8) refuse('jumps')('eight squares must be reached');
  return [320, 170, `A board with 5 rows and 5 columns. From the middle square ${name(s)} arrows lead to ${to.length} squares: ${and(to.map(name))}.`, b.grid + to.map((t) => b.box(t, 'hit', 3)).join('') + to.map((t) => arrow(at(b, s), [b.X(t) + 0.12 * (b.X(s) - b.X(t)), b.Y(t) + 0.12 * (b.Y(s) - b.Y(t))], 'line')).join('') + dot(...at(b, s)),
    `The knight stands on the middle square of a board of 5 by 5. It can go to the ${to.length} yellow squares. It may jump over the squares in between.`];
}
function opentour(_, lean) {
  need('opentour', lean, TOUR); const L = FIVE(), b = board(5, 5, 85, 10, 30); if (!isTour(5, 5, L) || isClosed(5, 5, L)) refuse('opentour')('the list must be a tour that is not closed');
  return [320, 170, `A line through all ${L.length} squares of a board of 5 by 5. It starts on ${name(L[0])} and ends on ${name(L.at(-1))}. In order: ${L.map(name).join(', ')}.`, b.grid + path(b, L) + ends(b, L),
    `A tour of 5 by 5 from our Lean files, with ${L.length} squares and ${L.length - 1} moves. It starts at the full dot and ends at the ring.`];
}
function looptour(_, lean) {
  need('looptour', lean, CLOSED); const L = SIX(), b = board(6, 6, 76, 10, 28); if (!isClosed(6, 6, L)) refuse('looptour')('the list must be a closed tour');
  return [320, 188, `A line through all ${L.length} squares of a board of 6 by 6. It starts on ${name(L[0])} and ends on ${name(L.at(-1))}. A dashed line leads from there back to the start. In order: ${L.map(name).join(', ')}.`, b.grid + path(b, L) + path(b, [L.at(-1), L[0]], 'line strong dash') + ends(b, L),
    `A closed tour of 6 by 6 from our Lean files. It starts at the full dot and ends at the ring. The dashed line is the one more move, back to the start.`];
}
export const TABLE = { rows: 6, columns: 12 };
function whichboards(_, lean) {
  need('whichboards', lean, WHICH); const { rows, columns } = TABLE, w = 22, left = 48, top = 36, cell = (m, n) => [left + w * (n - 1), top + w * (m - 1)], yes = [];
  const body = upTo(rows).flatMap((i) => upTo(columns - i).map((k) => { const [m, n] = [i + 1, i + 1 + k], [x, y] = cell(m, n), ok = hasClosed(m, n); if (ok) yes.push(`${m} by ${n}`); return `<rect class="${ok ? 'hit' : 'off'}" x="${x + 1}" y="${y + 1}" width="${w - 2}" height="${w - 2}"/>${ok ? dot(x + w / 2, y + w / 2, 4) : ''}`; })).join('');
  return [320, top + w * rows + 6, `A table of small boards. There is a closed tour for ${and(yes)}. For the other boards in the table there is none.`, body + upTo(columns).map((n) => text(left + w * n + w / 2, 30, String(n + 1), 'num')).join('') + upTo(rows).map((m) => text(40, top + w * m + 16, String(m + 1), 'num', 'end')).join('') + text(180, 13, 'n columns') + text(2, 30, 'rows', '', 'start'),
    `The boards with up to ${rows} rows and ${columns} columns, for m ≤ n. A yellow box with a dot: the claim says that there is a closed tour. An empty box: it says that there is none.`];
}
function pieces(_, lean) {
  need('pieces', lean, SMALL); const [m, n] = [3, 4], gone = [[0, 1], [2, 1]], P = parts(m, n, gone), b = board(m, n, 70, 10, 44); if (P.length !== 3 || P.length <= gone.length) refuse('pieces')('more pieces than squares taken away must be left');
  return [320, 152, `A board with ${m} rows and ${n} columns. The squares ${and(gone.map(name))} are taken away. ${P.map((p, i) => `Piece ${'ABC'[i]}: ${and(p.map(name))}.`).join(' ')}`, P.map((p, i) => p.map((s) => b.box(s, `t${i}`)).join('')).join('') + b.grid + P.map((p) => p.flatMap((s, i) => p.slice(i + 1).filter((t) => knightMove(s, t)).map((t) => path(b, [s, t], 'line'))).join('')).join('') + P.map((p, i) => p.map((s) => `<circle class="pt" cx="${b.X(s)}" cy="${b.Y(s)}" r="10"/>${text(b.X(s), b.Y(s) + 5, 'ABC'[i], 'num')}`).join('')).join('') + gone.map((s) => { const [x, y] = at(b, s); return `<path class="line strong" d="M${x - 9} ${y - 9}l18 18M${x - 9} ${y + 9}l18 -18"/>`; }).join(''),
    `The board of ${m} by ${n}, without the two squares with a cross. The lines are all moves that are left. The rest falls into ${P.length} pieces, A, B and C.`];
}
function gluing(_, lean) {
  need('gluing', lean, LARGE); const A = large('six_five'), { T, out, into } = glue(6, 5, 5, A, A), w = 23, l = board(6, 5, 25, 24, w), r = board(6, 5, 165, 24, w), b = board(6, 10, 45, 192, w), keep = (L) => steps([...L, L[0]]), half = ([p, q]) => [p, q].map(([a, c]) => [a, c - 5]);
  const draw = (g, S) => S.map((s) => path(g, s, 'line')).join('');
  return [320, 336, `Above, two boards with 6 rows and 5 columns, each with a closed tour. One step of each is dashed: ${out[0].map(name).join(' to ')}, and ${half(out[1]).map(name).join(' to ')}. Below, one board with 6 rows and 10 columns. Two new steps lead over the border: ${into.map((s) => s.map(name).join(' to ')).join(', and ')}.`,
    text(160, 16, 'before', 'num') + l.grid + r.grid + draw(l, keep(A).filter((s) => !isStep(s, out[0]))) + draw(r, keep(A).filter((s) => !isStep(s, half(out[1])))) + path(l, out[0], 'line strong dash') + path(r, half(out[1]), 'line strong dash')
    + text(160, 184, 'after', 'num') + b.grid + draw(b, keep(T).filter((s) => !into.some((t) => isStep(s, t)))) + into.map((s) => path(b, s, 'line strong')).join(''),
    `How larger boards follow from smaller ones. Above: two closed tours of 6 by 5. Take the two dashed steps out. Below: two new steps, drawn thick, join both tours to one.`];
}
function tourends(_, lean) {
  need('tourends', lean, ENDS); const L = FIVE(), b = board(5, 5, 85, 10, 30), even = (s) => (s[0] + s[1]) % 2 === 0, n = squares(5, 5).filter(even).length; if (!isTour(5, 5, L) || !even(L[0]) || !even(L.at(-1))) refuse('tourends')('the tour must start and end on the colour of the corner');
  return [320, 170, `A tour of 5 by 5 on a board in two colours. The colour of the corner has ${n} squares, and the other one has ${25 - n}. The tour starts on ${name(L[0])} and ends on ${name(L.at(-1))}. Both have the colour of the corner.`, dark(b, 5, 5) + b.grid + path(b, L, 'line') + ends(b, L),
    `One example, on 5 by 5. The colour of the corner is blue: ${n} squares, and ${25 - n} are white. The tour starts at the full dot and ends at the ring.`];
}
export const knight = Object.fromEntries(Object.entries({ jumps, opentour, looptour, whichboards, pieces, gluing, tourends }).map(([k, draw]) => [k, { needs: [], draw }]));
