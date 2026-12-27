// Pictures for the cards about a spin that grows without end in a smooth flow (openspec/changes/human-proof-cards/design.md, section 4). The
// rules are those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption].
import { and, curve, dec, lineTo, refuse, text, upTo } from './base.mjs';
import { need } from './spin.mjs';

const PI = Math.PI, n1 = (v) => dec(v, 1), EXISTS = '∃ (u₀ : Space 3 → Space 3) (v : Space 3 → ℝ → Space 3) (p : Space 3 → ℝ → ℝ), NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p';
const LOW = '∀ t ≥ 0, (∃ x, 4 * Real.pi ^ 2 * t ≤ ‖curl (v · t) x‖)', HIGH = '∀ x, ‖curl (v · t) x‖ ≤ 4 * Real.pi ^ 2 * (t + 1)';
/** The third coordinate of `stretch` in lean/LeanBoard/HeightIndep/Test.lean: how fast the fluid moves up at a place. */
export const upward = (t) => (x, y) => Math.sin(2 * PI * (x - t * Math.sin(2 * PI * y)));
/** The two lines of the theorem, and the greatest spin of this flow, which `stretch_curl` gives at the place 0. */
export const low = (t) => 4 * PI ** 2 * t, high = (t) => 4 * PI ** 2 * (t + 1), greatest = (t) => Math.hypot(low(t), 2 * PI, 2 * PI);
/** The width of a stripe where it is thinnest, at y = 0: half a period, and the edge leans by 2πt. */
export const thinnest = (t) => 0.5 / Math.hypot(1, 2 * PI * t);
/** The greatest speed at the time t: the root of the sum of two squared sines, over a grid of places. */
export const topSpeed = (t) => Math.max(...upTo(41).flatMap((i) => upTo(41).map((j) => { const [x, y] = [i / 40, j / 40]; return Math.hypot(Math.sin(2 * PI * y), upward(t)(x, y)); })));
export const TIMES = [0, 0.5, 1, 2];

/** The stripes where the fluid moves up: for each height y, x from k + t sin 2πy to half a period later, cut at the sides of the box. */
export function stripesAt(t, steps = 120) {
  const cut = (v) => Math.min(1, Math.max(0, v)), all = [];
  for (let k = -Math.ceil(t) - 1; k <= Math.ceil(t) + 1; k++) {
    let run = []; const close = () => { if (run.length > 1) all.push(run); run = []; };
    for (let i = 0; i <= steps; i++) { const y = i / steps, a = k + t * Math.sin(2 * PI * y), [l, r] = [cut(a), cut(a + 0.5)]; if (r > l) run.push([l, r, y]); else close(); }
    close();
  }
  return all;
}
function thinner(_, lean) {
  need('thinner', lean, EXISTS); const W = 134, at = [[12, 24], [174, 24], [12, 186], [174, 186]];
  return [320, 342, `Four pictures of one box from above. At the time 0 there is one straight stripe where the fluid moves up. At the times ${and(TIMES.slice(1).map(String))} it is bent more and more, and cut into thinner stripes.`,
    TIMES.map((t, i) => { const [x0, y0] = at[i], P = ([x, y]) => [x0 + W * x, y0 + W * (1 - y)]; return stripesAt(t).map((s) => { const pts = [...s.map(([l, , y]) => [l, y]), ...[...s].reverse().map(([, r, y]) => [r, y])]; return `<path class="in" d="${pts.map((p, j) => `${j ? 'L' : 'M'}${P(p).map(n1).join(' ')}`).join(' ')} Z"/>`; }).join('') + `<rect class="off" x="${x0}" y="${y0}" width="${W}" height="${W}"/>` + text(x0 + W / 2, y0 - 8, `t = ${t}`, 'num'); }).join(''),
    `The flow of our proof, seen from above. In the coloured stripes the fluid moves up, and between them down. Layers slide to the right and to the left, and pull the stripes thinner. At first the stripe is ${dec(thinnest(0), 2)} wide. At the time 2 the thinnest stripe is ${dec(thinnest(2), 2)} wide.`];
}
function between(_, lean) {
  need('between', lean, LOW, HIGH); const end = 2, X = (t) => 44 + 104 * t, top = high(end), Y = (v) => 140 - (112 * v) / top;
  if (upTo(41).some((i) => { const t = i / 10; return !(low(t) <= greatest(t) && greatest(t) <= high(t)); })) refuse('between')('the greatest spin must lie between the lines');
  return [320, 252, `The greatest spin over the time from 0 to ${end}, between two rising straight lines. At the time ${end} the lines are at ${n1(low(end))} and ${n1(high(end))}, and the spin is ${n1(greatest(end))}.`, text(8, 14, 'greatest spin', '', 'start') + lineTo([[X(0), Y(top) - 6], [X(0), Y(0)], [X(end) + 10, Y(0)]], 'line') + [low, high].map((f) => lineTo([[X(0), n1(Y(f(0)))], [X(end), n1(Y(f(end)))]], 'line dash')).join('') + `<path class="line thick" d="${curve(greatest, 0, end, X, Y, 60)}"/>`
    + text(X(0) - 6, Y(0) + 5, '0', '', 'end') + text(n1(X(0.9)), n1(Y(high(0.9)) - 12), '4π²(t + 1)', '', 'end') + text(n1(X(1.2)), n1(Y(low(1.2)) + 22), '4π²t', '', 'start') + [0, 1, 2].map((t) => text(X(t), 158, t ? `t = ${t}` : '0')).join('')
    + [['time', 36], ['4π²t', 104], ['spin', 176], ['4π²(t + 1)', 262]].map(([s, x]) => text(x, 184, s, 'num')).join('') + [0, 1, 2].map((t, i) => text(36, 204 + 18 * i, String(t)) + text(104, 204 + 18 * i, (low(t) ? n1(low(t)) : '0')) + text(176, 204 + 18 * i, n1(greatest(t))) + text(262, 204 + 18 * i, n1(high(t)))).join(''),
    'The thick curve is the greatest spin in the flow of our proof. The dashed lines are the two bounds of the theorem. The numbers are rounded.'];
}
/** A made-up growth that becomes infinite at the time 1. It is no flow. */
export const madeUp = (t) => 1 / (1 - t);
function growths(_, lean) {
  need('growths', lean, LOW, HIGH); const Y = (v) => 142 - (108 * v) / high(2), XL = (t) => 16 + 58 * t, XR = (t) => 180 + 80 * t, Q = (v) => 142 - 9 * v, stop = 1 - 1 / 12;
  return [320, 188, 'Two kinds of growth. On the left the greatest spin of our flow rises steadily for as long as we look. On the right a made-up curve shoots up beside a dashed line at the time 1, and never gets past it.',
    text(76, 14, 'our flow', 'num') + lineTo([[16, 28], [16, 142], [146, 142]], 'line') + `<path class="line thick" d="${curve(greatest, 0, 2.1, XL, Y, 50)}"/>` + [0, 1, 2].map((t) => text(XL(t), 160, String(t))).join('') + text(76, 182, 'finite at every time')
    + text(244, 14, 'only a sketch', 'num') + lineTo([[180, 28], [180, 142], [312, 142]], 'line') + `<path class="line" d="${curve(madeUp, 0, stop, XR, Q, 80)}"/>` + lineTo([[XR(1), 28], [XR(1), 142]], 'line dash') + text(XR(0), 160, '0') + text(XR(1), 160, '1') + text(244, 182, 'infinite at time 1'),
    'On the left is the greatest spin of the flow of our proof. On the right is a sketch of a breakdown. It is a made-up curve and not our flow: it becomes infinite at the time 1.'];
}
function speeds(_, lean) {
  need('speeds', lean, EXISTS); const X = (t) => 34 + 106 * t, Y = (v) => 118 - 42 * v, tops = upTo(5).map((i) => topSpeed(i / 2)), most = Math.max(...tops);
  if (most > 2 || Math.min(...tops) < most - 0.02) refuse('speeds')('the greatest speed must stay the same, below 2');
  return [320, 208, `The greatest speed is about ${n1(most)} at every time from 0 to 2. It stays below a line at 2.`, text(8, 14, 'greatest speed', '', 'start') + lineTo([[X(0), Y(2) - 8], [X(0), Y(0)], [X(2) + 10, Y(0)]], 'line') + lineTo([[X(0), Y(2)], [X(2), Y(2)]], 'line dash') + lineTo(tops.map((v, i) => [X(i / 2), Number(n1(Y(v)))]), 'line thick') + text(X(0) - 8, Y(2) + 5, '2', '', 'end') + text(X(0) - 8, Y(0) + 5, '0', '', 'end') + text(X(2) + 8, n1(Y(most) + 5), n1(most), 'num', 'start') + [0, 1, 2].map((t) => text(X(t), 136, t ? `t = ${t}` : '0')).join('')
    + [['time', 0], ['speed', 1], ['spin', 2]].map(([s, i]) => text(8, 162 + 19 * i, s, 'num', 'start')).join('') + TIMES.map((t, i) => text(94 + 64 * i, 162, String(t), 'num') + text(94 + 64 * i, 181, n1(topSpeed(t))) + text(94 + 64 * i, 200, n1(greatest(t)))).join(''),
    'The same flow. Its greatest speed stays the same, about 1.4, and so below 2. Only the spin grows, because the stripes get thinner. The theorem itself says nothing about the speed.'];
}
export const growth = Object.fromEntries(Object.entries({ thinner, between, growths, speeds }).map(([k, draw]) => [k, { needs: [], draw }]));
