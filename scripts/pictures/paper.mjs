// Pictures for the cards about regular polygons on graph paper (openspec/changes/human-proof-cards/design.md, section 4). The rules are
// those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption].
import { and, dec, dot, lineTo, refuse, text, upTo } from './base.mjs';
import { arrow, need, place } from './spin.mjs';

const PI = Math.PI, DIFFERENT = '3 ≤ n ∧ (∀ j k, v j = v k → j = k)', CIRCLE = '(∃ c, ∃ r : ℝ, ∀ k, dist (v k) c = r)', SIDES = '∃ s : ℝ, ∀ k, dist (v k) (v (k + 1)) = s', REGULAR = '(hv : IsRegularPolygon v)', FRACTIONS = '(hq : ∀ k i, ∃ q : ℚ, v k i = q)';
export const square2 = (p, q) => p.reduce((s, v, i) => s + (v - q[i]) ** 2, 0);
/** The squares of all sides, with the one from the last corner back to the first. */
export const sides2 = (P) => P.map((p, k) => square2(p, P[(k + 1) % P.length]));
export const same = (list, e = 1e-9) => list.every((v) => Math.abs(v - list[0]) < e);
/** The figures of lean/LeanBoard/Scherrer/Attack.lean and Test.lean. */
export const TILTED = [[0, 0], [3, 1], [2, 4], [-1, 3]], RHOMBUS = [[2, 0], [0, 1], [-2, 0], [0, -1]], RECTANGLE = [[0, 0], [2, 0], [2, 1], [0, 1]], TO_FRO = upTo(6).map((k) => [k % 2 ? -1 : 1, 0]), SPACE = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
/** n corners on the circle of radius 1, each a step of `by` times 360°/n after the one before: `star_ok` has n = 5 and by = 2. */
export const corners = (n, by = 1, from = PI / 2) => upTo(n).map((k) => [Math.cos(from + (2 * PI * by * k) / n), Math.sin(from + (2 * PI * by * k) / n)]);
/** The top corner of the triangle with equal sides over the points (0, 0) and (side, 0). */
export const SIDE = 4, top = (side) => [side / 2, (side * Math.sqrt(3)) / 2];
const minus = (v) => String(v).replace('-', '−'), name = (p) => `(${p.map(minus).join(', ')})`, ringAt = (x, y, r) => `<circle class="off" cx="${x}" cy="${y}" r="${dec(r, 1)}"/>`;
const paper = (X, Y, [a, b], [c, d]) => upTo(b - a + 1).map((i) => lineTo([[X(a + i), Y(c)], [X(a + i), Y(d)]], 'off')).join('') + upTo(d - c + 1).map((i) => lineTo([[X(a), Y(c + i)], [X(b), Y(c + i)]], 'off')).join('');
const shape = (P, X, Y, cls = 'line strong') => lineTo(P.map(([x, y]) => [X(x), Y(y)]), cls, ' Z') + P.map(([x, y]) => dot(X(x), Y(y), 4)).join('');

function tofro(_, lean) {
  need('tofro', lean, DIFFERENT); if (!same(sides2(TO_FRO)) || new Set(TO_FRO.map(String)).size !== 2) refuse('tofro')('six equal steps between two points');
  const X = (x) => 160 + 84 * x, y = 92, bend = (k) => (k % 2 ? 1 : -1) * (14 + 13 * Math.floor(k / 2)), way = (k) => { const s = k % 2 ? 1 : -1, x0 = X(-s), pts = upTo(21).map((i) => { const u = i / 20; return [x0 + s * 168 * u, y + 2.2 * bend(k) * 2 * u * (1 - u)]; }); return lineTo(pts, 'line') + arrow(pts[9], pts[11], 'line'); };
  return [320, 176, 'Two points, and six ways between them, to and fro. The first point is the corner v 0, v 2 and v 4. The second is v 1, v 3 and v 5.', TO_FRO.map((_, k) => way(k)).join('') + dot(X(1), y, 6) + dot(X(-1), y, 6) + text(X(1) + 12, y - 12, 'v 0', 'num', 'start') + text(X(1) + 12, y + 5, 'v 2', 'num', 'start') + text(X(1) + 12, y + 22, 'v 4', 'num', 'start') + text(X(-1) - 12, y - 12, 'v 1', 'num', 'end') + text(X(-1) - 12, y + 5, 'v 3', 'num', 'end') + text(X(-1) - 12, y + 22, 'v 5', 'num', 'end') + text(160, 166, 'not allowed: v 0 = v 2', 'num'),
    'What this keeps out: six steps to and fro between two points. All steps are equally long. But these are only two points, and no polygon with six corners.'];
}
function oncircle(_, lean) {
  need('oncircle', lean, CIRCLE); const c = [1, 2], r = Math.sqrt(square2(TILTED[0], c)), k = 26, X = (x) => 80 + k * (x - c[0]), Y = (y) => 84 - k * (y - c[1]), U = (x) => 236 + 34 * x, V = (y) => 84 - 34 * y;
  if (!same(TILTED.map((p) => square2(p, c))) || !same(sides2(RHOMBUS)) || same(RHOMBUS.map((p) => square2(p, [0, 0])))) refuse('oncircle')('the square must be on the circle, and the rhombus not');
  return [320, 184, 'On the left a square with all corners on one circle. On the right a flat rhombus with four equal sides. Only two of its corners are on the circle.', ringAt(X(c[0]), Y(c[1]), k * r) + shape(TILTED, X, Y) + dot(X(c[0]), Y(c[1]), 2.5) + text(X(c[0]) + 8, Y(c[1]) - 6, 'c', 'num', 'start') + ringAt(U(0), V(0), 68) + shape(RHOMBUS, U, V) + text(80, 178, 'allowed', 'num') + text(236, 178, 'not allowed', 'num'),
    'What this keeps out: a slanted figure with four equal sides that is no square. No circle goes through all four of its corners.'];
}
function unequal(_, lean) {
  need('unequal', lean, SIDES); const X = (x) => 92 + 68 * x, Y = (y) => 118 - 68 * y, m = [1, 0.5], s = sides2(RECTANGLE).map(Math.sqrt); if (same(s) || !same(RECTANGLE.map((p) => square2(p, m)))) refuse('unequal')('the corners must be on a circle, with unequal sides');
  return [320, 188, `A rectangle on a circle. Its sides are ${and(s.map(String))} long.`, ringAt(X(m[0]), Y(m[1]), 68 * Math.sqrt(square2(RECTANGLE[0], m))) + shape(RECTANGLE, X, Y) + text(X(1), Y(0) - 8, String(s[0]), 'num') + text(X(1), Y(1) + 20, String(s[2]), 'num') + text(X(2) - 10, Y(0.5) + 5, String(s[1]), 'num', 'end') + text(X(0) + 10, Y(0.5) + 5, String(s[3]), 'num', 'start') + text(160, 182, 'not allowed', 'num'),
    `What this keeps out: a rectangle that is no square. Its corners are on one circle, but its sides are ${s[0]} and ${s[1]} long.`];
}
const five = (P, x0, y0, r) => { const X = (x) => x0 + r * x, Y = (y) => y0 - r * y; return { X, Y, labels: P.map(([x, y], k) => text(dec(x0 + (r + 17) * x, 1), dec(y0 - (r + 14) * y + 5, 1), `v ${k}`, 'num')).join('') }; };
function closing(_, lean) {
  need('closing', lean, SIDES); const P = corners(5), { X, Y, labels } = five(P, 100, 98, 62), last = [P[4], P[0]].map(([x, y]) => [X(x), Y(y)]);
  return [320, 180, 'Five corners v 0 to v 4 and the five sides between them. The side from the last corner v 4 back to the first corner v 0 is drawn thick.', lineTo(P.map(([x, y]) => [X(x), Y(y)]), 'line') + lineTo(last, 'line strong') + P.map(([x, y]) => dot(X(x), Y(y), 4)).join('') + labels + upTo(5).map((k) => text(198, 44 + 24 * k, `k = ${k}:`, '', 'start') + text(246, 44 + 24 * k, `v ${k} to v ${(k + 1) % 5}`, k === 4 ? 'num' : '', 'start')).join(''),
    'An example with five corners. After the last corner v 4 comes v 0 again. So the thick side, which closes the figure, counts too.'];
}
function fivestar(_, lean) {
  need('fivestar', lean, SIDES, CIRCLE, DIFFERENT); const P = corners(5, 2), { X, Y, labels } = five(P, 160, 98, 66), s = sides2(P).map(Math.sqrt); if (!same(s) || !same(P.map((p) => square2(p, [0, 0]))) || s[0] < 1.5) refuse('fivestar')('five equal long lines on one circle');
  return [320, 184, 'A star with five points. Its corners v 0 to v 4 follow each other along the five long lines.', ringAt(160, 98, 66) + shape(P, X, Y) + labels,
    'A star that passes. Follow its long lines from v 0 to v 1 and so on. The five corners are different, on one circle, and all steps are equally long.'];
}
export const COUNTS = [3, 4, 5, 6];
function manysides(_, lean) {
  need('manysides', lean, REGULAR); return [320, 104, `Regular polygons with ${and(COUNTS.map(String))} corners.`, COUNTS.map((n, i) => { const x0 = 42 + 78 * i; return shape(corners(n, 1, PI / 2 + (n % 2 ? 0 : PI / n)), (x) => x0 + 30 * x, (y) => 44 - 30 * y, 'line') + text(x0, 96, `n = ${n}`, 'num'); }).join(''),
    'Regular polygons with n corners. The first four are drawn here, and there is one for each larger n too.'];
}
function almost(_, lean) {
  need('almost', lean, REGULAR, FRACTIONS); const T = top(SIDE), P = [[0, 0], [SIDE, 0], T], X = (x) => 100 + 34 * x, Y = (y) => 170 - 34 * y; if (!same(sides2(P)) || Math.abs(T[1] - Math.round(T[1])) < 0.1) refuse('almost')('the top corner must miss the crossings');
  return [320, 204, `A triangle on graph paper with three sides of the length ${SIDE}. Two corners are on crossings. The top corner lies between two lines, at the height ${dec(T[1], 2)}.`, paper(X, Y, [-1, 5], [0, 4]) + shape(P, X, Y) + text(X(0) - 4, Y(0) + 20, '(0, 0)', 'num') + text(X(SIDE) + 4, Y(0) + 20, `(${SIDE}, 0)`, 'num') + lineTo([[X(T[0]) + 8, Y(T[1])], [X(5) + 6, Y(T[1])]], 'line dash') + text(X(5) + 10, Y(T[1]) + 5, `${dec(T[1], 2)}…`, 'num', 'start'),
    `A triangle with three sides of the length ${SIDE}. Its top corner misses the crossings. The height is the root of ${SIDE ** 2 - (SIDE / 2) ** 2}, about ${dec(T[1], 2)}, and this is no fraction.`];
}
function tilted(_, lean) {
  need('tilted', lean, REGULAR, FRACTIONS, 'n = 4'); const s = sides2(TILTED), d = [square2(TILTED[0], TILTED[2]), square2(TILTED[1], TILTED[3])], X = (x) => 118 + 36 * x, Y = (y) => 180 - 36 * y; if (!same(s) || !same(d) || d[0] !== 2 * s[0]) refuse('tilted')('this must be a square');
  const at = [[-4, 20, 'middle'], [10, 5, 'start'], [0, -12, 'middle'], [-9, 5, 'end']];
  return [320, 208, `A square on graph paper, with the corners ${and(TILTED.map(name))}.`, paper(X, Y, [-1, 3], [0, 4]) + shape(TILTED, X, Y) + TILTED.map((p, i) => text(X(p[0]) + at[i][0], Y(p[1]) + at[i][1], name(p), 'num', at[i][2])).join(''),
    `A tilted square with all corners on crossings. Each side goes 3 steps one way and 1 step the other way. So its length is the root of 3² + 1² = ${s[0]}.`];
}
function spacetriangle(_, lean) {
  need('spacetriangle', lean, 'v : Fin n → EuclideanSpace ℝ (Fin 2)', REGULAR, 'n = 4'); const s = SPACE.map((p, k) => square2(p, SPACE[(k + 1) % 3])); if (!same(s)) refuse('spacetriangle')('the sides must be equal');
  const at = (p) => { const [x, y] = place(p); return [138 + 96 * x, 128 + 96 * y]; }, O = at([0, 0, 0]), P = SPACE.map(at), t = [[-10, 14, 'end'], [12, 5, 'start'], [12, -2, 'start']];
  return [320, 194, `Three axes in space, and a triangle with the corners ${and(SPACE.map(name))}.`, SPACE.map((p) => lineTo([O, at(p.map((v) => 1.12 * v))], 'line dash')).join('') + lineTo(P, 'line strong', ' Z') + P.map(([x, y], i) => dot(x, y) + text(dec(x + t[i][0], 1), dec(y + t[i][1], 1), name(SPACE[i]), 'num', t[i][2])).join(''),
    `In space it is false. This triangle has whole-number corners. Its three sides are equally long: the square of each is ${s[0]}.`];
}
export const polygons = Object.fromEntries(Object.entries({ tofro, oncircle, unequal, closing, fivestar, manysides, almost, tilted, spacetriangle }).map(([k, draw]) => [k, { needs: [], draw }]));
