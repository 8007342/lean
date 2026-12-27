// Pictures for the cards about two flows that start near each other (openspec/changes/human-proof-cards/design.md, section 4). The rules are
// those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption].
import { and, curve, dec, dot, lineTo, refuse, text, upTo } from './base.mjs';
import { need } from './spin.mjs';

const PI = Math.PI, A = 0.1, n1 = (v) => dec(v, 1), TWO = ['PeriodicSolutionOn (Icc 0 T) nu u₀ v p', 'PeriodicSolutionOn (Icc 0 T) nu w₀ w q'], FAR = '‖v x t - w x t‖ ^ 2', BOUND = 'Real.exp (2 * G * t) *';
/** Layers that a side wind a carries along, without friction: `driftVel` in lean/LeanBoard/Stability/Test.lean; a = 0 is `refVel`. */
export const layers = (a) => (x, t) => [a, Math.sin(2 * PI * (x - a * t))];
/** The integral over the box of the squared difference of the layers with the side wind a and those without. */
export const distance = (a, t) => a * a + 1 - Math.cos(2 * PI * a * t);
/** When it is a² + 2 for the first time, the largest that it can be: the time in `drift_shear_grows`. */
export const whenLarge = (a) => 1 / (2 * a);
/** The steepest slope of the layers without a side wind. */
export const STEEP = 2 * PI;
export const bound = (a, t) => Math.exp(2 * STEEP * t) * distance(a, 0);
/** A difference that is 0 but for one narrow place, with the height h and the given integral of its square. */
export function peak(h, total) {
  const shape = (r) => (Math.abs(r) < 1 ? (1 - r * r) ** 2 : 0), half = total / (h * h * (256 / 315)); return { half, f: (x) => h * shape((x - 0.5) / half) };
}
const axes = (X, Y, end, top) => lineTo([[X(0), Y(top)], [X(0), Y(0)], [X(end) + 10, Y(0)]], 'line');

function pair(_, lean) {
  need('pair', lean, ...TWO); const X = (x) => 34 + 210 * x, times = [0, 1.5], Y = (i) => (v) => 62 + 108 * i - 30 * v;
  return [320, 212, `Two waves at the times ${and(times.map(String))}. At first they lie on each other. Later one of them has moved a little to the right.`, times.map((t, i) => { const y = Y(i), at = (a) => (x) => layers(a)(x, t)[1]; return text(8, 20 + 108 * i, `t = ${t}`, 'num', 'start') + lineTo([[X(0), y(0)], [X(1), y(0)]], 'off') + `<path class="line thick" d="${curve(at(0), 0, 1, X, y, 80)}"/><path class="line dash" d="${curve(at(A), 0, 1, X, y, 80)}"/>` + text(X(1) + 8, n1(y(at(0)(1)) + (i ? -4 : -6)), 'w', 'num', 'start') + text(X(1) + 8, n1(y(at(A)(1)) + (i ? 12 : 14)), 'v', '', 'start'); }).join(''),
    `An example: layers that slide up and down, without friction. The flow v has a side wind of speed ${A}, and w has none. At the time 0 the waves lie on each other. Later they do not.`];
}
function slopes(_, lean) {
  need('slopes', lean, '(hG : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G)'); const X = (x) => 34 + 206 * x, G = Math.ceil(STEEP * 10) / 10, Y = (v) => 118 - 13.5 * v, f = (x) => Math.abs(STEEP * Math.cos(2 * PI * x));
  return [320, 140, `A curve with peaks of height ${dec(STEEP, 2)}, below the line G = ${G}.`, text(8, 14, 'steepness of w', '', 'start') + axes(X, Y, 1, G + 0.4) + `<path class="line thick" d="${curve(f, 0, 1, X, Y, 160)}"/>` + lineTo([[X(0), n1(Y(G))], [X(1) + 6, n1(Y(G))]], 'line dash') + text(X(1) + 12, n1(Y(G) + 5), `G = ${G}`, 'num', 'start') + text(X(0) - 6, Y(0) + 5, '0', '', 'end') + text(X(0.5), 136, 'places across the layers'),
    `The layers w of the example, at every time. Their slope is steepest where they pass from up to down. There it has the size 2π, about ${dec(STEEP, 2)}. So G = ${G} will do.`];
}
function average(_, lean) {
  need('average', lean, `∫ x in {x : Space n | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ${FAR}`); const total = A * A, P = peak(0.5, total), W = 128, Y = (v) => 118 - 180 * v, both = [{ f: () => A, most: A, x0: 12 }, { f: P.f, most: 0.5, x0: 176 }];
  return [320, 172, `Two differences along a line. The first is ${A} everywhere. The second is 0 almost everywhere, with one narrow peak of ${both[1].most}. Both integrals of the square are ${dec(total, 2)}.`, both.map(({ f, most, x0 }) => { const X = (x) => x0 + W * x; return lineTo([[X(0), Y(0)], [X(1), Y(0)]], 'off') + `<path class="line thick" d="${curve(f, 0, 1, X, Y, 160)}"/>` + text(X(0.5), 142, `largest: ${most}`) + text(X(0.5), 164, `integral: ${dec(total, 2)}`, 'num'); }).join('') + text(8, 14, 'size of the difference', '', 'start'),
    `Two differences with the same integral of the square. On the left the flows are ${A} apart everywhere. On the right they agree almost everywhere, but at one place they are 0.5 apart.`];
}
function grows(_, lean) {
  need('grows', lean, FAR, `≤ ${BOUND}`); const end = 5, X = (t) => 34 + 44 * t, Y = (v) => 142 - 52 * v, top = 2.2, far = (t) => distance(A, t), cut = Math.log(top / distance(A, 0)) / (2 * STEEP), times = [0, 0.2, 0.4, 0.6];
  if (upTo(501).some((i) => far(i / 100) > bound(A, i / 100) + 1e-12)) refuse('grows')('the distance must stay below the bound');
  return [320, 262, `Two curves over the time from 0 to ${end}. The distance rises slowly from ${dec(far(0), 2)} to ${dec(far(end), 2)}. The bound rises above ${top} before the time ${dec(cut, 1)}.`, text(8, 14, 'distance', '', 'start') + axes(X, Y, end, top) + text(X(0) - 6, Y(2) + 5, '2', '', 'end') + text(X(0) - 6, Y(0) + 5, '0', '', 'end') + `<path class="line dash" d="${curve((t) => bound(A, t), 0, cut, X, Y, 60)}"/>` + `<path class="line thick" d="${curve(far, 0, end, X, Y, 80)}"/>` + text(n1(X(cut) + 8), Y(top) + 12, 'the bound', '', 'start') + text(X(end) - 2, n1(Y(far(end)) - 8), 'real', 'num', 'end') + [1, 2, 3, 4, 5].map((t) => text(X(t), 160, t === 5 ? 't = 5' : String(t))).join('')
    + [['time', 40], ['real', 122], ['bound', 210]].map(([s, x]) => text(x, 184, s, 'num')).join('') + times.map((t, i) => text(40, 203 + 17 * i, String(t)) + text(122, 203 + 17 * i, dec(far(t), 3)) + text(210, 203 + 17 * i, dec(bound(A, t), 2))).join(''),
    `The two flows of the example. The real distance stays below the bound. Here the bound is far too large after a short time. The theorem says “at most”, and no more.`];
}
function later(_, lean) {
  need('later', lean, '∀ t ∈ Icc 0 T, ∫ x in', BOUND, '‖u₀ x - w₀ x‖ ^ 2'); const all = [0.2, 0.1, 0.05], X = (t) => 34 + 23 * t, Y = (v) => 130 - 46 * v, top = Math.max(...all.map((a) => distance(a, whenLarge(a))));
  return [320, 254, `Three curves that rise to about 2. The smaller the change at the start, the later: at the times ${and(all.map((a) => String(whenLarge(a))))}.`, text(8, 14, 'distance', '', 'start') + axes(X, Y, 10.6, top + 0.15) + text(X(0) - 6, Y(2) + 5, '2', '', 'end') + text(X(0) - 6, Y(0) + 5, '0', '', 'end') + all.map((a) => `<path class="line strong" d="${curve((t) => distance(a, t), 0, whenLarge(a), X, Y, 60)}"/>` + dot(n1(X(whenLarge(a))), n1(Y(distance(a, whenLarge(a))))) + text(n1(X(whenLarge(a))), 148, String(whenLarge(a)))).join('') + text(X(0), 148, 't = 0')
    + [['side wind', 52], ['at the start', 154], ['large at', 258]].map(([s, x]) => text(x, 180, s, 'num')).join('') + all.map((a, i) => text(52, 200 + 18 * i, String(a)) + text(154, 200 + 18 * i, String(Number(distance(a, 0).toFixed(6)))) + text(258, 200 + 18 * i, `t = ${whenLarge(a)}`)).join(''),
    'The same example with three side winds. A smaller change at the start also becomes large, but later. This is proved in Lean for these flows.'];
}
export const nearby = Object.fromEntries(Object.entries({ pair, slopes, average, grows, later }).map(([k, draw]) => [k, { needs: [], draw }]));
