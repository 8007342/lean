// Pictures for the cards about dominoes (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Every covering is checked square by square with the rules of Defs/Dominoes.lean. Each type gives [width, height, text alternative, drawing, caption].
// A square is [row, column], counted from 0, and (0, 0) is dark. A board is { m: rows, n: columns, S: missing squares }. A domino is [square, square].
// A board looks the same in light and in dark mode, so that dark squares stay dark. Its colours are fixed for that reason.
import { and, refuse, text, upTo } from './base.mjs';
import { need } from './spin.mjs';

const BOARD = 'Finset.range m ×ˢ Finset.range n', DOMINO = '∃ r c, D = {(r, c), (r, c + 1)} ∨ D = {(r, c), (r + 1, c)}', COVERED = '(∀ D ∈ T, IsDomino D) ∧ (∀ D ∈ T, D ⊆ R) ∧ ∀ x ∈ R, ∃! D, D ∈ T ∧ x ∈ D';
const SAME = '(R.filter fun x => (x.1 + x.2) % 2 = 0).card = (R.filter fun x => (x.1 + x.2) % 2 = 1).card', THREE = '(∀ m n, 2 ≤ m → 2 ≤ n → ∀ S ⊆ board m n, S.card ≤ 3 →', ONE = `${THREE} (Covered (board m n \\ S) ↔ SameNumber (board m n \\ S)))`;
const EVEN = '∀ m n, 2 ≤ m → 2 ≤ n → Even (m * n) → m * n ≠ 4 →', FOUR = `${EVEN} ∃ S ⊆ board m n, S.card = 4 ∧ SameNumber (board m n \\ S) ∧ ¬ Covered (board m n \\ S)`;
const INK = '#191919', DARK = '#a39073', LIGHT = '#f3ebd8', GRID = '#757575', f1 = (x) => String(Math.round(x * 10) / 10), name = ([r, c]) => `(${r}, ${c})`, same = (p, q) => p[0] === q[0] && p[1] === q[1];
export const isDark = ([r, c]) => (r + c) % 2 === 0;
export const near = ([r, c], [x, y]) => Math.abs(r - x) + Math.abs(c - y) === 1;
/** The squares that are left on a board. */
export const left = ({ m, n, S = [] }) => upTo(m).flatMap((r) => upTo(n).map((c) => [r, c])).filter((p) => !S.some((q) => same(p, q)));
export const numbers = (B) => { const R = left(B), d = R.filter(isDark).length; return [d, R.length - d]; };
export const covers = (B, T) => { const R = left(B), C = T.flat(); return T.every(([p, q]) => near(p, q)) && C.length === R.length && R.every((p) => C.filter((q) => same(p, q)).length === 1); };
/** A covering, or null: each dark square looks for a light partner, and may ask another one to move. */
export function cover(B) {
  const R = left(B), D = R.filter(isDark), Q = R.filter((p) => !isDark(p)), to = D.map((p) => upTo(Q.length).filter((j) => near(p, Q[j]))), mate = Q.map(() => -1); if (D.length !== Q.length) return null;
  const find = (i, seen) => to[i].some((j) => { if (seen.has(j)) return false; seen.add(j); if (mate[j] >= 0 && !find(mate[j], seen)) return false; mate[j] = i; return true; });
  return D.every((_, i) => find(i, new Set())) ? Q.map((q, j) => [D[mate[j]], q]) : null;
}
const sure = (type, B) => { const T = cover(B); if (!T || !covers(B, T)) refuse(type)('this board must have a covering'); return T; };
/** The four squares that part 2 takes away, as in LeanBoard/Gomory/Link.lean. */
export const fourGone = (m, n) => (n >= 3 ? [[0, 1], [1, 0], [1, 1], [0, 2]] : [[0, 1], [1, 0], [1, 1], [2, 0]]);

function show(B, x, y, w) {
  const at = ([r, c]) => `M${f1(x + w * c)} ${f1(y + w * r)}`, sq = (p) => `${at(p)}h${w}v${w}h-${w}z`, R = left(B), S = B.S ?? [], all = [...R, ...S];
  return `<path d="${R.filter(isDark).map(sq).join('')}" fill="${DARK}"/><path d="${R.filter((p) => !isDark(p)).map(sq).join('')}" fill="${LIGHT}"/><path d="${all.map(sq).join('')}" fill="none" stroke="${GRID}" stroke-width=".8"/>${S.length ? `<path class="line" d="${S.map((p) => `${at(p)}l${w} ${w}m0 -${w}l-${w} ${w}`).join('')}"/>` : ''}`;
}
const tiles = (T, x, y, w, fill = '#9cc6f5') => { const e = w * 0.13; return `<g fill="${fill}" fill-opacity=".8" stroke="${INK}" stroke-width="${f1(Math.min(2, w * 0.08))}">${T.map(([p, q]) => { const r = Math.min(p[0], q[0]), c = Math.min(p[1], q[1]), lies = p[0] === q[0]; return `<rect x="${f1(x + w * c + e)}" y="${f1(y + w * r + e)}" width="${f1((lies ? 2 : 1) * w - 2 * e)}" height="${f1((lies ? 1 : 2) * w - 2 * e)}" rx="${f1(w * 0.2)}"/>`; }).join('')}</g>`; };
const frame = ([r, c], x, y, w) => `<rect x="${f1(x + w * c + 2)}" y="${f1(y + w * r + 2)}" width="${f1(w - 4)}" height="${f1(w - 4)}" fill="none" stroke="#7a0019" stroke-width="4"/>`;
const rowNames = (m, n, x, y, w) => upTo(n).map((c) => text(x + w * (c + 0.5), y - 7, String(c), 'num')).join('') + upTo(m).map((r) => text(x - 8, y + w * (r + 0.5) + 5, String(r), 'num', 'end')).join('');
const count = ([d, l]) => `${d} dark, ${l} light`;

function domboard(_, lean) {
  need('domboard', lean, BOARD); const B = { m: 3, n: 5 }, w = 40;
  return [320, 156, 'A board with 3 rows and 5 columns. The rows have the numbers 0 to 2, and the columns 0 to 4. The square (1, 3) has a frame.', show(B, 66, 26, w) + frame([1, 3], 66, 26, w) + rowNames(3, 5, 66, 26, w),
    `An example with m = 3 rows and n = 5 columns, so ${left(B).length} squares. The square in the frame is (1, 3): row 1 and column 3.`];
}
function dompair(_, lean) {
  need('dompair', lean, DOMINO); const B = { m: 3, n: 5 }, T = [[[0, 1], [0, 2]], [[1, 3], [2, 3]]], w = 40; if (!T.every(([p, q]) => near(p, q))) refuse('dompair')('both must be dominoes');
  return [320, 156, `A board with two dominoes. One covers ${T[0].map(name).join(' and ')} in one row. The other one covers ${T[1].map(name).join(' and ')} in one column.`, show(B, 66, 26, w) + tiles(T, 66, 26, w) + rowNames(3, 5, 66, 26, w),
    `Two dominoes. One covers ${T[0].map(name).join(' and ')}, in one row. The other one covers ${T[1].map(name).join(' and ')}, in one column.`];
}
function domcover(_, lean) {
  need('domcover', lean, COVERED); const B = { m: 4, n: 5, S: [[0, 0], [2, 3]] }, T = sure('domcover', B), w = 34;
  return [320, 152, `A board of 4 by 5 without the squares ${and(B.S.map(name))}. ${T.length} dominoes cover the other ${left(B).length} squares.`, show(B, 75, 8, w) + tiles(T, 75, 8, w),
    `An example: R is a board of 4 by 5 without the two crossed squares. ${T.length} dominoes cover its ${left(B).length} squares. None lies on a crossed square.`];
}
function domcolour(_, lean) {
  need('domcolour', lean, SAME); const B = { m: 3, n: 5, S: [] }, C = { m: 3, n: 5, S: [[0, 3], [1, 1], [2, 4]] }, w = 28; if (numbers(B)[0] === numbers(B)[1] || numbers(C)[0] !== numbers(C)[1]) refuse('domcolour')('one board must have equal numbers');
  return [320, 118, `Two boards of 3 by 5 in two colours. The whole board has ${count(numbers(B))} squares. Without the squares ${and(C.S.map(name))} it has ${count(numbers(C))} squares.`, [B, C].map((x, i) => show(x, 8 + 164 * i, 8, w) + text(78 + 164 * i, 110, count(numbers(x)), 'num')).join(''),
    `On the left all squares are there: ${count(numbers(B))}, so not as many. On the right three are missing: ${count(numbers(C))}, so as many.`];
}
function domthree(_, lean) {
  need('domthree', lean, THREE); const L = [{ m: 2, n: 3, S: [] }, { m: 4, n: 4, S: [[0, 0]] }, { m: 3, n: 5, S: [[0, 2], [0, 3]] }, { m: 5, n: 5, S: [[1, 1], [1, 2], [4, 0]] }], w = 16; let x = 4; if (!L.every((b) => b.m >= 2 && b.n >= 2 && b.S.length <= 3)) refuse('domthree')('all must be allowed');
  const s = L.map((b) => { const W = Math.max(52, b.n * w), o = show(b, x + (W - b.n * w) / 2, 8, w) + text(x + W / 2, 108, `${b.m} by ${b.n}`, 'num') + text(x + W / 2, 125, b.S.length ? `${b.S.length} missing` : 'whole'); x += W + 12; return o; }).join('');
  return [320, 132, `Four boards that are allowed: ${L.map((b) => `${b.m} by ${b.n} with ${b.S.length || 'no'} missing squares`).join(', ').replace('1 missing squares', '1 missing square')}.`, s, 'Four boards that this card allows. The numbers of dark and light squares do not matter yet.'];
}
function domiff(_, lean) {
  need('domiff', lean, ONE); const A = { m: 5, n: 5, S: [[0, 1], [2, 2], [3, 3]] }, B = { m: 5, n: 5, S: [[0, 1], [2, 3], [3, 3]] }, T = sure('domiff', A), w = 26; if (cover(B) || numbers(A)[0] !== numbers(A)[1]) refuse('domiff')('the right board must have no covering');
  return [320, 162, `Two boards of 5 by 5, each without three squares. On the left ${count(numbers(A))} squares are left, and ${T.length} dominoes cover them. On the right it is ${count(numbers(B))}, and no covering exists.`, [A, B].map((x, i) => show(x, 10 + 170 * i, 8, w) + (i ? '' : tiles(T, 10, 8, w)) + text(75 + 170 * i, 155, count(numbers(x)), 'num')).join(''),
    `Two examples with three missing squares. On the left the numbers are equal, and here is a covering. On the right they differ, and there is none.`];
}
function domeven(_, lean) {
  need('domeven', lean, EVEN); const ok = (m, n) => (m * n) % 2 === 0 && m * n !== 4, P = [2, 3, 4, 5, 6], w = 26, x = 108, y = 34, cells = P.flatMap((m) => P.map((n) => [m, n]));
  return [320, 172, `A table of the boards with 2 to 6 rows and 2 to 6 columns, with the number of squares. ${cells.filter(([m, n]) => ok(m, n)).length} are marked: the number is even and is not 4.`, cells.map(([m, n]) => `<rect class="${ok(m, n) ? 'in' : 'off'}" x="${x + w * (n - 2) + 1}" y="${y + w * (m - 2) + 1}" width="${w - 2}" height="${w - 2}" rx="4"/>${text(x + w * (n - 1.5), y + w * (m - 1.5) + 5, String(m * n), 'num')}`).join('') + P.map((k) => text(x + w * (k - 1.5), y - 6, String(k), 'num') + text(x - 8, y + w * (k - 1.5) + 5, String(k), 'num', 'end')).join('') + text(x + w * 2.5, 12, 'columns n') + text(x - 26, y + w * 2.5 + 5, 'rows m', '', 'end'),
    'The number of squares m · n, for small boards. Blue: the boards that this part speaks about. The empty ones are left out.'];
}
function domfour(_, lean) {
  need('domfour', lean, FOUR); const B = { m: 4, n: 5, S: fourGone(4, 5) }, w = 34, N = numbers(B); if (N[0] !== N[1] || cover(B) || B.S.length !== 4 || left(B).some((p) => near(p, [0, 0]))) refuse('domfour')('the corner must stand alone');
  return [320, 172, `A board of 4 by 5 without the squares ${and(B.S.map(name))}. ${count(N)} squares are left. The corner (0, 0) has a frame, and both squares next to it are missing.`, show(B, 75, 8, w) + frame([0, 0], 75, 8, w) + text(160, 164, count(N), 'num'),
    `An example on 4 by 5: ${count(N)} squares are left. Both squares beside the corner in the frame are missing.`];
}
export const dominoes = Object.fromEntries(Object.entries({ domboard, dompair, domcover, domcolour, domthree, domiff, domeven, domfour }).map(([k, draw]) => [k, { needs: [], draw }]));
