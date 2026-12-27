// Pictures for the cards about the greatest spin of a flow in the plane (openspec/changes/human-proof-cards/design.md, section 4). The rules
// are those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption].
import { and, curve, dec, dot, lineTo, refuse, ring, text, upTo } from './base.mjs';
import { FLOWS, vorticity, waveSpin } from './flows.mjs';
import { arrow, curl, need } from './spin.mjs';

const PI = Math.PI, NU = 0.01, n1 = (v) => dec(v, 1), BEFORE = '∀ x, m ≤ vorticity (v · s) x ∧ vorticity (v · s) x ≤ M', AFTER = '∀ x, m ≤ vorticity (v · t) x ∧ vorticity (v · t) x ≤ M';
/** What is left at the time t of the crossed waves (sin 2πx₂, sin 2πx₁), and the smallest and the greatest spin then. */
export const left = (nu, t) => Math.exp(-4 * PI ** 2 * nu * t);
export const range = (nu, t) => { const all = upTo(21).flatMap((i) => upTo(21).map((j) => left(nu, t) * waveSpin(i / 20, j / 20))); return [Math.min(...all), Math.max(...all)]; };
/** Layers that a wind of speed 1 carries upwards, without friction: `drift` in lean/LeanBoard/PlaneSpin/Attack.lean. */
export const drift = (t) => (x, y) => [Math.sin(2 * PI * (y - t)), 1];
export const driftSpin = (t) => (y) => vorticity(drift(t), 0, y);
/** A flow in space that makes its own spin stronger: `stretch` in lean/LeanBoard/HeightIndep/Test.lean. */
export const stretch = (t) => ([x, y]) => [Math.sin(2 * PI * y), 0, Math.sin(2 * PI * (x - t * Math.sin(2 * PI * y)))];
export const stretchSpin = (t) => Math.hypot(...curl(stretch(t), [0, 0, 0]));

function spots(_, lean) {
  need('spots', lean, 'vorticity (v · s) x'); const w = 168, X = (x) => 8 + w * x, Y = (y) => 180 - w * y, at = [['A', 0.125, 0.5], ['B', 0.5, 0.125], ['C', 0.75, 0.75]].map(([s, x, y]) => ({ s, x, y, spin: vorticity(FLOWS.waves, x, y) })), grid = upTo(8).map((i) => (i + 0.5) / 8);
  if (!(at[0].spin > 1 && at[1].spin < -1 && Math.abs(at[2].spin) < 1e-6)) refuse('spots')('the three places must have spin above 0, below 0 and 0');
  return [320, 200, `Arrows of a flow in one box, and three places. The spin is ${and(at.map((p) => `${Math.abs(p.spin) < 1e-6 ? '0' : n1(p.spin)} at ${p.s}`))}.`, `<rect class="off" x="8" y="12" width="${w}" height="${w}"/>` + grid.flatMap((x) => grid.map((y) => { const [a, b] = FLOWS.waves(x, y), h = Math.hypot(a, b); return h < 0.15 || at.some((p) => Math.abs(X(p.x) - X(x)) < 14 && Y(p.y) - Y(y) < 24 && Y(y) - Y(p.y) < 12) ? '' : arrow([X(x) - 6.5 * a, Y(y) + 6.5 * b], [X(x) + 6.5 * a, Y(y) - 6.5 * b], 'line'); })).join('')
    + at.map((p) => dot(X(p.x), Y(p.y), 6) + text(X(p.x), n1(Y(p.y) - 11), p.s, 'num')).join('') + text(200, 24, 'place', '', 'start') + text(276, 24, 'spin') + at.map((p, i) => text(206, 58 + 40 * i, p.s, 'num', 'start') + text(276, 58 + 40 * i, Math.abs(p.spin) < 1e-6 ? '0' : n1(p.spin), 'num')).join(''),
    'One box of a flow that repeats. At each place the spin is one number. Above 0 the fluid turns against the clock, below 0 it turns with the clock. At C it does not turn: there it only moves on.'];
}
function ranges(_, lean) {
  need('ranges', lean, BEFORE, AFTER); const [s, t] = [1, 3], all = [s, t].map((q) => range(NU, q)), M = Math.ceil(all[0][1]), m = -M, X = (q) => 60 + 66 * q, Y = (v) => 96 - 6.4 * v;
  if (!(all[1][1] < all[0][1] && all[0][1] < M)) refuse('ranges')('the later range must be the narrower one');
  return [320, 186, `Two ranges between the lines m = −${M} and M = ${M}. At the time ${s} the spin goes from ${n1(all[0][0])} to ${n1(all[0][1])}. At the time ${t} it goes from ${n1(all[1][0])} to ${n1(all[1][1])}.`,
    [[M, `M = ${M}`], [m, `m = −${M}`]].map(([v, name]) => lineTo([[X(0), Y(v)], [296, Y(v)]], 'line dash') + text(X(0) - 6, n1(Y(v) + 5), name, 'num', 'end')).join('') + lineTo([[X(0), Y(0)], [296, Y(0)]], 'off') + text(X(0) - 6, Y(0) + 5, '0', '', 'end')
    + all.map(([a, b], i) => { const x = X([s, t][i]); return `<rect class="in" x="${x - 9}" y="${n1(Y(b))}" width="18" height="${n1(Y(a) - Y(b))}"/>` + text(x + 15, n1(Y(b) + 14), n1(b), '', 'start') + text(x + 15, n1(Y(a) - 4), n1(a), '', 'start') + text(x, 178, i ? `t = ${t}` : `s = ${s}`, 'num'); }).join(''),
    `An example with friction, ν = ${NU}: the flow of crossed waves. Each bar holds the spin at all places of the box at one time. The lines are the bounds. They need not touch the bar.`];
}
function cools(_, lean) {
  need('cools', lean, BEFORE, AFTER); const X = (a) => 34 + 226 * a, Y = (v) => 100 - 5.6 * v, times = [0, 1, 3], f = (t) => (a) => left(NU, t) * waveSpin(a, a + 0.5), tops = times.map((t) => f(t)(0));
  return [320, 206, `The spin along a diagonal, at the times ${and(times.map(String))}. The highest value falls from ${n1(tops[0])} to ${n1(tops[1])} and ${n1(tops[2])}. The lowest rises.`, text(8, 14, 'the spin', '', 'start') + lineTo([[X(0), Y(0)], [X(1), Y(0)]], 'off') + text(X(0) - 6, Y(0) + 5, '0', '', 'end') + times.map((t, i) => `<path class="line${i ? '' : ' thick'}" d="${curve(f(t), 0, 1, X, Y, 80)}"/>` + text(X(1) + 8, n1(Y(tops[i]) + 5), `t = ${t}`, '', 'start')).join('')
    + arrow([X(0.5), Y(f(0)(0.5)) - 3], [X(0.5), Y(f(3)(0.5)) + 3], 'line strong') + arrow([X(0), Y(tops[0]) + 3], [X(0), Y(tops[2]) - 3], 'line strong') + text(X(0.5), 196, 'places on a diagonal of the box'),
    `The same example. The curves show the spin at three times, and the thick curve is the first. Friction works like heat that spreads: the hottest spot cools, and the coldest one warms.`];
}
function carried(_, lean) {
  need('carried', lean, BEFORE); const X = (y) => 34 + 236 * y, Y = (v) => 76 - 7 * v, R = 2 * PI, all = [0, 0.5].map((t) => ({ t, f: driftSpin(t) })), [a, b] = all.map((p) => p.f(0));
  if (Math.abs(a + R) > 1e-4 || Math.abs(b - R) > 1e-4) refuse('carried')('the spin at the place 0 must go from the lowest value to the highest');
  return [320, 166, `Two waves of spin over the height, at the times 0 and 0.5. Both lie between ${dec(-R)} and ${dec(R)}. At the height 0 the spin is ${dec(a)} first and ${dec(b)} later.`, text(8, 14, 'the spin', '', 'start') + [R, -R].map((v) => lineTo([[X(0), Y(v)], [X(1) + 6, Y(v)]], 'line dash') + text(X(1) + 10, n1(Y(v) + 5), dec(v, 1), '', 'start')).join('') + all.map((p, i) => `<path class="line${i ? '' : ' thick'}" d="${curve(p.f, 0, 1, X, Y, 80)}"/>`).join('') + dot(X(0), Y(a)) + ring(X(0), Y(b)) + text(X(0), 148, 'place 0') + text(X(1), 148, 'height 1'),
    `Why every place counts. A wind carries this spin along, without friction. The thick curve is the time 0, the thin one is the time 0.5. At the place 0 the spin goes from ${n1(a)} to ${n1(b)}. The range stays.`];
}
function pulled(_, lean) {
  need('pulled', lean, '{v : Space 2 → ℝ → Space 2}', AFTER); const end = 2, top = stretchSpin(end), X = (t) => 40 + 96 * t, Y = (v) => 128 - (100 * v) / top, flat = Math.max(...upTo(21).map((i) => Math.abs(driftSpin(1)(i / 20))));
  if (!(top > 5 * flat)) refuse('pulled')('the spin in space must grow');
  return [320, 156, `Two curves over the time from 0 to ${end}. In the plane the greatest spin stays ${n1(flat)}. In space it is ${n1(stretchSpin(0))} at first and ${n1(top)} at the end.`, text(8, 14, 'size of the spin', '', 'start') + lineTo([[X(0), Y(top) - 6], [X(0), Y(0)], [X(end) + 12, Y(0)]], 'line') + `<path class="line thick" d="${curve(stretchSpin, 0, end, X, Y, 60)}"/>` + lineTo([[X(0), n1(Y(flat))], [X(end), n1(Y(flat))]], 'line dash') + text(X(end) + 8, Y(top) + 5, 'space', 'num', 'start') + text(X(end) + 14, n1(Y(flat) + 2), 'plane', 'num', 'start') + [0, 1, 2].map((t) => text(X(t), 146, t ? `t = ${t}` : '0')).join(''),
    `Two exact flows without friction. In the plane a wind only carries the spin along. In space this flow pulls its own spin longer, and that makes it stronger: about ${Math.round(top)} at the time ${end}.`];
}
export const planeSpin = Object.fromEntries(Object.entries({ spots, ranges, cools, carried, pulled }).map(([k, draw]) => [k, { needs: [], draw }]));
