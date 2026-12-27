// Pictures for the cards about points with whole-number distances (openspec/changes/human-proof-cards/design.md, section 4). The rules are
// those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption].
import { and, dec, dot, lineTo, refuse, text, upTo } from './base.mjs';
import { need } from './spin.mjs';

const PLANE = '(S : Set (EuclideanSpace ℝ (Fin 2)))', MANY = '(hinf : S.Infinite)', WHOLE = '(hd : ∀ p ∈ S, ∀ q ∈ S, ∃ n : ℤ, dist p q = (n : ℝ))', LINE = 'a ≠ b ∧ S ⊆ {x | ∃ t : ℝ, x = a + t • (b - a)}';
/** The distance of two points with whole coordinates: a whole number if there is one, or else undefined. No rounding decides. */
export const wholeDistance = ([a, b], [c, d]) => { const s = (a - c) ** 2 + (b - d) ** 2, r = Math.round(Math.sqrt(s)); return r * r === s ? r : undefined; };
/** The triangle with the sides 3, 4, 5 of lean/LeanBoard/Anning/Test.lean. */
export const TRIANGLE = [[0, 0], [3, 0], [0, 4]];
const names = ['A', 'B', 'C'], minus = (v) => String(v).replace('-', '−');

/** Eight points on a circle with radius 125/2. They are (125/2) w² for w = zᵏ and w = i zᵏ, with z = (3 + 4i)/5 and k = 0, 1, 2, 3. All
    of it is whole numbers: a point is kept as twice 125 times its coordinates, so `on` is 250 times as large as the drawing. */
export const eight = (() => {
  const times = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c], power = (z, k) => (k ? times(z, power(z, k - 1)) : [1, 0]);
  // w² has the length 5²ᵏ; multiplied by 125² / 5²ᵏ it has the length 125² for each k.
  return upTo(8).map((j) => { const k = j % 4, w = power([3, 4], k), [a, b] = times(w, w), f = (j < 4 ? 1 : -1) * 125 ** 2 / 25 ** k; return [a * f, b * f]; });
})();
/** The distance of two of these points. The lists are 250 times too large, so their distance is divided by 250, and it must come out whole. */
export const between8 = (p, q) => { const d = wholeDistance(p, q); return d !== undefined && d % 250 === 0 ? d / 250 : undefined; };

function coordinates(_, lean) {
  need('coordinates', lean, PLANE); const X = (x) => 86 + 38 * x, Y = (y) => 186 - 38 * y, p = [3, 4], d = wholeDistance([0, 0], p); if (!d) refuse('coordinates')('the distance must be whole');
  return [320, 214, `The plane with squared paper. The points (0, 0) and (${p.join(', ')}) are ${d} apart.`, upTo(6).map((i) => lineTo([[X(i), Y(4.3)], [X(i), Y(0)]], 'off')).join('') + upTo(5).map((i) => lineTo([[X(0), Y(i)], [X(5), Y(i)]], 'off')).join('') + lineTo([[X(0), Y(0)], [X(3), Y(0)], [X(3), Y(4)]], 'line dash') + lineTo([[X(0), Y(0)], [X(3), Y(4)]], 'line strong') + dot(X(0), Y(0)) + dot(X(3), Y(4))
    + text(X(0) - 8, Y(0) + 5, '(0, 0)', 'num', 'end') + text(X(3) + 9, Y(4) - 6, '(3, 4)', 'num', 'start') + text(X(1.5), Y(0) + 18, '3') + text(X(3) + 9, Y(2) + 5, '4', '', 'start') + text(X(1.5) - 10, Y(2) - 4, String(d), 'num', 'end'),
    `Two points of the plane. Their distance is what a ruler measures: the root of 3² + 4² = ${d * d}, and that is ${d}.`];
}
export const STEPS = upTo(9).map((i) => i - 4);
function wholepoints(_, lean) {
  need('wholepoints', lean, MANY); const X = (n) => 160 + 32 * n, [a, b] = [-1, 3], y = 70;
  return [320, 122, `Points in a row at the places ${and(STEPS.map(minus))}. The row goes on at both ends. The points at ${minus(a)} and ${b} are ${b - a} apart.`, lineTo([[6, y], [314, y]], 'off') + STEPS.map((n) => dot(X(n), y) + text(X(n), y + 26, minus(n), n === a || n === b ? 'num' : '')).join('') + text(12, y - 10, '…', 'num') + text(308, y - 10, '…', 'num') + lineTo([[X(a), y - 12], [X(a), 34], [X(b), 34], [X(b), y - 12]], 'line') + text((X(a) + X(b)) / 2, 26, String(b - a), 'num'),
    'An example of such a set: the points (n, 0), one for each whole number n. The dots say that they go on without end in both directions.'];
}
const corners = (X, Y) => lineTo(TRIANGLE.map(([x, y]) => [X(x), Y(y)]), 'line', ' Z') + TRIANGLE.map(([x, y]) => dot(X(x), Y(y))).join('');
function everypair(_, lean) {
  need('everypair', lean, WHOLE); const X = (x) => 26 + 28 * x, Y = (y) => 146 - 28 * y, D = TRIANGLE.map((p) => TRIANGLE.map((q) => wholeDistance(p, q))); if (D.flat().includes(undefined)) refuse('everypair')('all distances must be whole');
  const C = (i) => 200 + 40 * i, R = (i) => 62 + 34 * i;
  return [320, 182, `A triangle with the corners A, B and C, and a table of the distances of each corner to each corner: ${D.map((r, i) => `from ${names[i]} they are ${and(r.map(String))}`).join('; ')}.`, corners(X, Y) + text(X(0) - 4, Y(0) + 24, 'A', 'num') + text(X(3), Y(0) + 24, 'B', 'num') + text(X(0) + 14, Y(4) - 2, 'C', 'num') + text(236, 14, 'q', 'num') + text(140, 101, 'p', 'num') + names.map((n, i) => text(C(i), 34, n, 'num') + text(166, R(i) + 5, n, 'num')).join('') + lineTo([[180, 42], [306, 42]], 'line') + D.flatMap((r, i) => r.map((d, j) => text(C(j), R(i) + 5, String(d)))).join(''),
    'Three points A, B and C, and all nine choices of p and q. Each choice gives one distance.'];
}
function wholeornot(_, lean) {
  need('wholeornot', lean, WHOLE); const X = (x) => 40 + 30 * x, Y = (y) => 148 - 30 * y, d = TRIANGLE.map((p, i) => wholeDistance(p, TRIANGLE[(i + 1) % 3])), q = 90, x0 = 200, y0 = 148; if (d.includes(undefined) || wholeDistance([0, 0], [1, 1]) !== undefined) refuse('wholeornot')('only the triangle may pass');
  const at = [[x0, y0], [x0 + q, y0], [x0 + q, y0 - q], [x0, y0 - q]];
  return [320, 206, `On the left a triangle with the sides ${and(d.map(String))}. On the right a square with the side 1. Its diagonal is about ${dec(Math.SQRT2, 2)}.`, corners(X, Y) + text(X(1.5), Y(0) + 18, String(d[0])) + text(X(1.5) + 10, Y(2) - 6, String(d[1]), '', 'start') + text(X(0) - 10, Y(2) + 5, String(d[2]), '', 'end') + lineTo(at, 'line', ' Z') + lineTo([at[0], at[2]], 'line dash') + at.map(([x, y]) => dot(x, y)).join('') + text(x0 + q / 2, y0 + 18, '1') + text(x0 - 12, y0 - q / 2 + 5, '1') + text(x0 + q / 2 - 4, y0 - q / 2 - 12, dec(Math.SQRT2, 2), '', 'end') + text(85, 194, 'all are whole', 'num') + text(245, 194, 'one is not', 'num'),
    'The triangle passes: its three distances are whole numbers. The square with side 1 fails. Its diagonal is the root of 2, and no whole number has the square 2.'];
}
const SCALE = [-1, 0, 0.5, 1, 2];
function throughtwo(_, lean) {
  need('throughtwo', lean, LINE); const a = [116, 116], b = [186, 82], at = (t) => a.map((v, i) => v + t * (b[i] - v)), y = ([x]) => a[1] + ((x - a[0]) * (b[1] - a[1])) / (b[0] - a[0]);
  return [320, 176, `A straight line through two points a and b. The number t is 0 at a and 1 at b. It is marked at ${and(SCALE.map(minus))}.`, lineTo([[8, y([8])], [312, y([312])]], 'line') + SCALE.map((t) => { const [x, h] = at(t), end = t === 0 || t === 1; return dot(x, h, end ? 6 : 3.5) + text(x + 4, h + 24, `t = ${minus(t)}`, end ? 'num' : '', 'start') + (end ? text(x - 4, h - 14, t ? 'b' : 'a', 'num') : ''); }).join(''),
    'The line through a and b. Each number t gives one point of it: go t times the way from a to b. Below 0 the point lies before a, and above 1 beyond b.'];
}
/** Places on a line at 0, 1, 3, 6, 10, 15, …: whole numbers, so all distances are whole, and most places stay empty. */
export const SPREAD = upTo(6).map((i) => (i * (i + 1)) / 2);
function onlysome(_, lean) {
  need('onlysome', lean, 'S ⊆ {x | ∃ t : ℝ, x = a + t • (b - a)}'); const P = (n) => [30 + 16 * n, 130 - 6 * n];
  return [320, 172, `A slanted line with points on it, at the places ${and(SPREAD.map(String))}. Between them the line is empty.`, lineTo([P(-1.4), P(17.6)], 'line') + SPREAD.map((n) => { const [x, y] = P(n); return dot(x, y) + text(x + 2, y + 24, String(n), 'num'); }).join('') + text(P(17)[0], P(17)[1] - 10, '…', 'num') + text(112, 42, 'nothing of S here') + lineTo([[124, 50], [P(8)[0] - 3, P(8)[1] - 6]], 'line'),
    'An example of S: points at the places 0, 1, 3, 6, 10, 15 and so on, without end. They all lie on the line, but most of the line is empty.'];
}
function eightpoints(_, lean) {
  need('eightpoints', lean, MANY, WHOLE, LINE); const O = [160, 136], P = eight.map(([x, y]) => [O[0] + (96 * x) / 15625, O[1] - (96 * y) / 15625]), all = eight.flatMap((p, i) => eight.slice(i + 1).map((q) => between8(p, q))); if (all.includes(undefined)) refuse('eightpoints')('all distances must be whole');
  const from = eight.slice(1).map((q) => between8(eight[0], q));
  return [320, 272, `Eight points on a circle. From the first one lines go to the other seven, with the lengths ${and([...from].sort((a, b) => a - b).map(String))}.`, `<circle class="off" cx="${O[0]}" cy="${O[1]}" r="96"/>` + P.slice(1).map((p) => lineTo([P[0], p], 'line')).join('') + P.map(([x, y]) => dot(x, y)).join('') + P.slice(1).map(([x, y], i) => { const u = (x - O[0]) / 96, v = (y - O[1]) / 96; return text(dec(O[0] + 118 * u, 1), dec(O[1] + 114 * v + 5, 1), String(from[i]), 'num'); }).join(''),
    `Eight points on a circle of the radius 62.5. All their ${all.length} distances are whole numbers. The numbers at the points are the distances to the point on the right.`];
}
/** The three fixed points, a further point, and the bound of `card_le`: 2 (2a + 1)(2b + 1). */
export const FURTHER = [3, 4], most = (a, b) => 2 * (2 * a + 1) * (2 * b + 1);
function anchors(_, lean) {
  need('anchors', lean, MANY, WHOLE); const X = (x) => 40 + 34 * x, Y = (y) => 170 - 34 * y, r = TRIANGLE.map((p) => wholeDistance(p, FURTHER)), [ab, ac] = [1, 2].map((i) => wholeDistance(TRIANGLE[0], TRIANGLE[i])); if (r.includes(undefined)) refuse('anchors')('all distances must be whole');
  const [k, m] = [r[0] - r[1], r[0] - r[2]], row = (y, a, b, c) => text(178, y, a, '', 'start') + text(178, y + 18, b, 'num', 'start') + text(178, y + 36, c, '', 'start');
  return [320, 214, `Three points A, B and C, the corners of a triangle, and a further point P. P is ${r[0]} from A, ${r[1]} from B and ${r[2]} from C. The differences are ${k} and ${m}.`, corners(X, Y) + TRIANGLE.map((p) => lineTo([[X(p[0]), Y(p[1])], [X(3), Y(4)]], 'line dash')).join('') + dot(X(3), Y(4)) + text(X(0) - 6, Y(0) + 22, 'A', 'num') + text(X(3), Y(0) + 22, 'B', 'num') + text(X(0) - 6, Y(4) - 12, 'C', 'num') + text(X(3) + 4, Y(4) - 12, 'P', 'num')
    + row(48, 'PA minus PB', `${r[0]} − ${r[1]} = ${k}`, `never beyond ±${ab}`) + row(126, 'PA minus PC', `${r[0]} − ${r[2]} = ${m}`, `never beyond ±${ac}`),
    `Why it is true. P has only ${2 * ab + 1} times ${2 * ac + 1} pairs of whole differences to choose from. At most two points share a pair. So there are at most ${most(ab, ac)} points.`];
}
export const distances = Object.fromEntries(Object.entries({ coordinates, wholepoints, everypair, wholeornot, throughtwo, onlysome, eightpoints, anchors }).map(([k, draw]) => [k, { needs: [], draw }]));
