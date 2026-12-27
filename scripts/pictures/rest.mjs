// Pictures for the cards about a flow that comes to rest (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build. Each type gives
// [width, height, text alternative, drawing, caption].
import { and, curve, dec, dot, lineTo, refuse, ring, text, upTo } from './base.mjs';
import { arrow, need } from './spin.mjs';

const PI2 = Math.PI ** 2, NU = 0.01, WIND = 1, n1 = (v) => dec(v, 1), SMALL = 1e-9;
/** The mean of f over one box, at the middles of 48 parts. For these few sines it is the integral, up to rounding. */
const mean = (f) => upTo(48).reduce((s, i) => s + f((i + 0.5) / 48), 0) / 48;
/**
 * The speed at the height y of layers that slide along the wind: `layers` in lean/LeanBoard/Decay/RestTest.lean, with a wind of speed 1 in
 * the direction in which they slide. With k = 2 the stripes are half as wide. Friction then slows them four times as fast.
 */
export const speed = (nu, t, k = 1) => (y) => WIND + Math.exp(-4 * PI2 * k * k * nu * t) * Math.sin(2 * Math.PI * k * y);
/** What the theorem speaks of: the integral over one box of |v − m|², where m is the mean of the start. */
export const stirring = (nu, t, k = 1) => { const m = mean(speed(nu, 0, k)); return mean((y) => (speed(nu, t, k)(y) - m) ** 2); };
/** The number K in the factor exp(−(K π² ν t)) of the Lean. */
export function rateOf(type, lean) {
  const K = lean.replace(/\s+/g, ' ').match(/Real\.exp \(-\((\d+) \* Real\.pi \^ 2 \* nu \* t\)\) \*/)?.[1];
  if (!K) refuse(type)('“Real.exp (-(8 * Real.pi ^ 2 * nu * t)) *” is not in this Lean');
  return Number(K);
}
export const factor = (K, nu, t) => Math.exp(-K * PI2 * nu * t);

// ---- the box in one, two and three directions ---------------------------------------------------------
function boxes(_, lean) {
  need('boxes', lean, 'Space n | ∀ i, x i ∈ Ico (0 : ℝ) 1}');
  const s = 66, y0 = 104, [a, b, c] = [14, 116, 220], P = ([x, y, z]) => [c + (x + y * 0.42) * s, y0 - (z + y * 0.34) * s];
  // A side belongs to the box where a coordinate is 0, and not where one is 1.
  const corners = upTo(8).map((n) => [n & 1, (n >> 1) & 1, n >> 2]), edges = corners.flatMap((p, i) => [1, 2, 4].filter((q) => !(i & q)).map((q) => [p, corners[i | q]])), inside = ([p, q]) => p.every((v, i) => v !== q[i] || v === 0);
  const flat = edges.filter(([p, q]) => !p[2] && !q[2]), F = ([x, y]) => [b + x * s, y0 - y * s], face = [[0, 0], [1, 0], [1, 1], [0, 1]], pane = (pts) => lineTo(pts, 'pane', 'Z');
  const draw = (all, at) => all.map((e) => lineTo(e.map(at), inside(e) ? 'line strong' : 'line dash')).join('');
  const body = lineTo([[a, y0], [a + s, y0]], 'line strong') + dot(a, y0) + ring(a + s, y0)
    + pane(face.map(F)) + draw(flat, F)
    + pane(face.map(([x, y]) => P([x, y, 0]))) + pane(face.map(([x, z]) => P([x, 0, z]))) + pane(face.map(([y, z]) => P([0, y, z]))) + draw(edges, P)
    + [[a + s / 2, 'n = 1'], [b + s / 2, 'n = 2'], [c + s / 2, 'n = 3']].map(([x, t]) => text(x, 130, t, 'num')).join('') + [a, b, c].flatMap((x) => [text(x, 122, '0'), text(x + s, 122, '1')]).join('');
  return [320, 138, `A line from 0 to 1, a square with sides of length 1, and a cube with edges of length 1. Of the ${flat.length} sides of the square, ${flat.filter(inside).length} belong to it. Of the ${edges.length} edges of the cube, ${edges.filter(inside).length} do.`, body,
    'The box for one, two and three directions. Its length, its area or its volume is 1. The thick lines belong to it, and the dashed ones do not. For n above 3 we cannot draw it, but the rule is the same.'];
}

// ---- the wind, and what is left without it ------------------------------------------------------------
const YS = upTo(13).map((i) => i / 12), Y = (y) => 138 - 112 * y;
// One column: a name, the line for the speed 0, and at each height an arrow or a bar as long as f says.
function column(x0, name, f, unit, { cls = 'line thick', bar = false, middle = x0 } = {}) {
  const X = (v) => x0 + unit * v;
  return text(middle, 14, name) + lineTo([[x0, Y(0)], [x0, Y(1)]], 'line dash') + `<path class="off" d="${upTo(65).map((k) => `${k ? 'L' : 'M'}${n1(X(f(k / 64)))} ${n1(Y(k / 64))}`).join(' ')}"/>`
    + YS.filter((y) => Math.abs(f(y)) * unit > 1).map((y) => (bar ? lineTo([[x0, Y(y)], [X(f(y)), Y(y)]], cls) : arrow([x0, Y(y)], [X(f(y)), Y(y)], cls))).join('');
}
function wind({ show }, lean) {
  const start = show === 'start', t = start ? 0 : 1, v = speed(NU, t), m = mean(speed(NU, 0)), left = (y) => v(y) - m;
  need('wind', lean, 'Space n | ∀ i, y i ∈ Ico (0 : ℝ) 1}, u₀ y', start ? '‖u₀ x - ∫ y in' : '‖v x t - ∫ y in'); need('wind', lean, 'u₀ y‖ ^ 2');
  if (Math.abs(m - WIND) > SMALL) refuse('wind')(`the mean of the start is ${m}, not the wind`);
  const total = stirring(NU, t), body = start
    ? column(12, 'the start u₀', v, 40, { cls: 'line', middle: 52 }) + column(140, 'its mean', () => m, 40, { cls: 'line', middle: 160 }) + column(262, 'what is left', left, 40)
    : column(12, 'flow at t = 1', v, 40, { cls: 'line', middle: 54 }) + column(166, 'minus the mean', left, 40) + column(250, 'squared', (y) => left(y) ** 2, 60, { bar: true, middle: 276 }) + text(160, 162, `total of the squares: ${dec(total)}`, 'num');
  return [320, start ? 148 : 170, `The speed of layers that slide along the wind, at 13 heights. The mean of the start is ${dec(m, 1)}. ${start ? 'The start, its mean, and the difference of the two.' : `The flow at the time 1, the flow minus the mean of the start, and the square of that. The total of the squares is about ${dec(total)}.`}`, body,
    start ? `An example: layers that slide, with a wind to the right. The speed at the height y is 1 + sin 2πy, and its mean is 1. Without the mean, half of the layers go to the right and half to the left.`
      : `The same layers at the time t = 1, with the viscosity ν = ${NU}. The mean of the start is the wind of speed 1. We take it away and square what is left. The integral of the squares over one box is about ${dec(total)}. At the start it was ${dec(stirring(NU, 0), 1)}.`];
}

// ---- how fast it fades --------------------------------------------------------------------------------
const NUS = [0, 0.005, 0.02];
const axes = (X, y, end, name) => text(8, y(1) - 12, name, '', 'start') + lineTo([[X(0), y(1) - 6], [X(0), y(0)], [X(end) + 12, y(0)]], 'line') + text(X(0) - 6, y(1) + 5, '1', '', 'end') + text(X(0) - 6, y(0) + 5, '0', '', 'end');
function fades(_, lean) {
  const K = rateOf('fades', lean), X = (t) => 26 + 206 * t, y = (v) => 134 - 104 * v, f = (nu, t) => factor(K, nu, t);
  const body = axes(X, y, 1, 'the factor') + NUS.map((nu) => `<path class="line strong" d="${curve((t) => f(nu, t), 0, 1, X, y, 40)}"/>` + text(X(1) + 8, n1(y(f(nu, 1)) + 5), `ν = ${nu}`, '', 'start')).join('') + text(X(1), 152, 't = 1')
    + text(52, 180, 'viscosity', 'num') + text(156, 180, 'factor at 1', 'num') + text(262, 180, 'its root', 'num') + NUS.map((nu, i) => text(52, 200 + 18 * i, String(nu)) + text(156, 200 + 18 * i, dec(f(nu, 1))) + text(262, 200 + 18 * i, dec(Math.sqrt(f(nu, 1))))).join('');
  return [320, 246, `The factor over the time from 0 to 1, for the viscosities ${and(NUS.map(String))}. All three begin at 1. At the time 1 they are at ${and(NUS.map((nu) => dec(f(nu, 1))))}.`, body,
    `The factor in the Lean, for three viscosities. Without friction it stays 1. The factor is for the square of the speed. For the speed itself we take the root, in the last column. The numbers are rounded.`];
}
const END = 2;
function stripes(_, lean) {
  const K = rateOf('stripes', lean); need('stripes', lean, '≤ Real.exp');
  const bound = (k) => (t) => factor(K, NU, t) * stirring(NU, 0, k), part = (k) => (t) => stirring(NU, t, k), ts = upTo(9).map((i) => (END * i) / 8), start = stirring(NU, 0);
  if (Math.abs(stirring(NU, 0, 2) - start) > SMALL) refuse('stripes')('the two flows do not start with the same total');
  for (const k of [1, 2]) if (upTo(101).some((i) => part(k)((END * i) / 100) > bound(k)((END * i) / 100) + SMALL)) refuse('stripes')('one of the flows lies above the bound');
  if (ts.some((t) => Math.abs(part(1)(t) - bound(1)(t)) > SMALL)) refuse('stripes')('the wide stripes do not reach the bound');
  const small = (x0, k, name) => { const at = (yy) => 82 - 56 * yy; return text(x0 + 32, 14, name, 'num') + lineTo([[x0, at(0)], [x0, at(1)]], 'line dash') + `<path class="off" d="${upTo(65).map((i) => `${i ? 'L' : 'M'}${n1(x0 + 32 * speed(NU, 0, k)(i / 64))} ${n1(at(i / 64))}`).join(' ')}"/>` + upTo(17).filter((i) => speed(NU, 0, k)(i / 16) > 0.04).map((i) => arrow([x0, at(i / 16)], [x0 + 32 * speed(NU, 0, k)(i / 16), at(i / 16)], 'line')).join(''); };
  const X = (t) => 26 + (222 * t) / END, y = (v) => 234 - (110 * v) / start, one = part(2)(1);
  const body = small(48, 1, 'wide stripes') + small(208, 2, 'finer stripes') + text(8, 112, 'total of the squares', '', 'start') + lineTo([[X(0), 118], [X(0), y(0)], [X(END) + 12, y(0)]], 'line') + `<path class="line dash" d="${curve(bound(1), 0, END, X, y, 60)}"/><path class="line strong" d="${curve(part(2), 0, END, X, y, 60)}"/>`
    + ts.map((t) => dot(X(t), y(part(1)(t)), 3.5)).join('') + text(n1(X(1) + 8), n1(y(part(1)(1)) - 8), 'wide: on the bound', '', 'start') + text(n1(X(0.46)), n1(y(0.16)), 'finer', '', 'start') + text(X(0), 252, '0') + text(X(1), 252, 't = 1') + text(X(END), 252, `t = ${END}`);
  return [320, 260, `Two flows of layers that slide, and the total of the squares for each over the time from 0 to ${END}. Both begin at ${dec(start, 1)}. At the time 1 the bound and the wide stripes are at ${dec(bound(1)(1))}, and the finer stripes are at ${dec(one)}.`, body,
    `Two examples with the wind 1 and the viscosity ν = ${NU}. The dashed curve is the bound for both. The dots are the wide stripes, and they lie on it. The thick curve is the finer stripes. At t = 1 the bound is about ${dec(bound(1)(1))}, and the finer stripes are at about ${dec(one)}.`];
}

export const resting = {
  boxes: { needs: [], draw: boxes }, wind: { needs: ['show'], shows: ['start', 'later'], draw: wind },
  fades: { needs: [], draw: fades }, stripes: { needs: [], draw: stripes },
};
