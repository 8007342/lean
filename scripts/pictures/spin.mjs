// Pictures for the cards about the spin of a flow in space and about its total over time (openspec/changes/human-proof-cards/design.md,
// section 4). The rules are those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card
// stops the build. Each type gives [width, height, text alternative, drawing, caption].
import { and, curve, dec, dot, lineTo, refuse, text, upTo } from './base.mjs';

const squash = (s) => s.replace(/\s+/g, ' ');
export const need = (type, lean, ...parts) => { for (const s of parts) if (!squash(lean).includes(s)) refuse(type)(`“${s}” is not in this Lean`); };
const n1 = (v) => dec(v, 1), whole = (v) => String(Math.round(v * 1e6) / 1e6).replace(/^-0$/, '0').replace('-', '−');
export function arrow([x, y], [X, Y], cls) {
  const a = Math.atan2(Y - y, X - x), h = Math.min(7, Math.hypot(X - x, Y - y) * 0.45), end = (s) => [X - h * Math.cos(a + s), Y - h * Math.sin(a + s)];
  return lineTo([[x, y], [X, Y]], cls) + lineTo([end(0.5), [X, Y], end(-0.5)], cls);
}

// ---- the curl in space --------------------------------------------------------------------------------
/** The rigid rotation x ↦ a × x, as in lean/LeanBoard/BKM/CurlTest.lean. */
export const rotation = (a) => (x) => [a[1] * x[2] - a[2] * x[1], a[2] * x[0] - a[0] * x[2], a[0] * x[1] - a[1] * x[0]];
/** The curl of a flow in space at a point, with the signs and the order of lean/LeanBoard/Defs/Curl.lean. */
export function curl(f, x, h = 1e-4) {
  const d = (i, j) => { const at = (s) => f(x.map((v, k) => (k === i ? v + s : v)))[j]; return (at(h) - at(-h)) / (2 * h); };
  return [d(1, 2) - d(2, 1), d(2, 0) - d(0, 2), d(0, 1) - d(1, 0)];
}
// The first axis comes towards the reader, the second goes to the right, the third goes up. So the three are a right hand.
const seen = ([a, b, c], [x0, y0], k) => [x0 + k * (b - 0.5 * a), y0 - k * (c - 0.42 * a)];
export const place = (x) => seen(x, [0, 0], 1);
function paddle({ axes }, lean) {
  need('paddle', lean, 'fderiv ℝ v x (EuclideanSpace.single 1 1) 2 - fderiv ℝ v x (EuclideanSpace.single 2 1) 1', 'fderiv ℝ v x (EuclideanSpace.single 2 1) 0 - fderiv ℝ v x (EuclideanSpace.single 0 1) 2', 'fderiv ℝ v x (EuclideanSpace.single 0 1) 1 - fderiv ℝ v x (EuclideanSpace.single 1 1) 0');
  if (!Array.isArray(axes) || axes.length !== 2 || axes[0] === axes[1] || !axes.every((i) => [1, 2, 3].includes(i))) refuse('paddle')('"axes" needs two different axes out of 1, 2 and 3');
  const all = axes.map((k, side) => {
    const e = [0, 1, 2].map((i) => (i === k - 1 ? 1 : 0)), f = rotation(e), w = curl(f, [0.3, -0.2, 0.5]), o = [76 + side * 164, 116], P = (x) => seen(x, o, 38), [i, j] = [k % 3, (k + 1) % 3];
    const on = (t, r = 1) => [0, 1, 2].map((m) => (m === i ? r * Math.cos(t) : m === j ? r * Math.sin(t) : 0)), unit = (m, r) => [0, 1, 2].map((q) => (q === m ? r : 0));
    const wheel = lineTo(upTo(48).map((t) => P(on((t * Math.PI) / 24))), 'in', 'Z') + upTo(4).map((t) => { const p = on((t * Math.PI) / 2 + 0.5), v = f(p); return lineTo([P(unit(0, 0)), P(p)], 'line') + arrow(P(p), P(p.map((c, m) => c + 0.62 * v[m])), 'line'); }).join('');
    const axis = upTo(3).map((m) => { const r = m === 1 ? 1.5 : m === 0 ? 2.4 : 2.5, [x, y] = P(unit(m, r + (m === 0 ? 0.32 : 0.24))); return lineTo([P(unit(m, 0)), P(unit(m, r))], 'line dash') + text(n1(x), n1(y + 4), `x${'₁₂₃'[m]}`); }).join('');
    return { name: ['first', 'second', 'third'][k - 1], w: `(${w.map(whole).join(', ')})`, body: axis + wheel + arrow(P(unit(0, 0)), P(w), 'line strong') + text(o[0], 184, `curl = (${w.map(whole).join(', ')})`, 'num') };
  });
  return [320, 194, `Two paddle wheels on three axes. One turns about the ${all[0].name} axis, with curl ${all[0].w}. The other turns about the ${all[1].name} axis, with curl ${all[1].w}.`, all.map((a) => a.body).join(''),
    `Two flows that turn like a solid wheel, with the speed of rotation 1. In one unit of time they turn by about 57 degrees, one unit of angle. The thin arrows show the flow. The thick arrow is the curl. It lies along the axis, and its length is 2, twice the speed of rotation. Seen from its tip, the wheel turns against the clock.`];
}

// ---- a bound for each time ----------------------------------------------------------------------------
/** The size of the curl of the layers e^(-4π²νt) (sin 2πx₂, 0, 0) for 4π²ν = 1, as in lean/LeanBoard/BKM/CriterionTest.lean. */
export const layerSpin = (y, t) => 2 * Math.PI * Math.exp(-t) * Math.abs(Math.cos(2 * Math.PI * y));
const PLACES = [0, 1 / 8, 1 / 6, 1 / 4], NAMES = ['0', '1/8', '1/6', '1/4'], TIMES = [0, 0.5, 1, 1.5, 2];
function roof(p, lean) {
  need('roof', lean, '∀ t ∈ Ico 0 T, ∀ x, ‖curl (v · t) x‖ ≤ b t');
  const X = (t) => 36 + t * 118, Y = (v) => 142 - v * 18, b = (t) => 2 * Math.PI * Math.exp(-t);
  if (TIMES.some((t) => Math.max(...PLACES.map((y) => layerSpin(y, t))) > b(t) + 1e-9)) refuse('roof')('a dot lies above the curve');
  const body = lineTo([[X(0), 12], [X(0), Y(0)], [312, Y(0)]], 'line') + `<path class="line strong" d="${curve(b, 0, 2.25, X, Y)}"/>` + TIMES.map((t) => PLACES.map((y) => dot(X(t), Y(layerSpin(y, t)), 3.5)).join('') + text(n1(X(t)), 160, String(t))).join('') + text(306, 160, 't') + text(n1(X(0.5)), n1(Y(b(0.2)) - 6), 'b(t)', 'num', 'start') + text(30, n1(Y(b(0)) + 4), n1(b(0)), '', 'end') + text(30, 146, '0', '', 'end');
  return [320, 168, `At five times, four dots for the size of the curl at four places, and a curve b(t) that no dot passes. The curve falls from ${n1(b(0))} to ${n1(b(2))}.`, body,
    `An example: layers that slide over each other, slowed by friction. The dots are the sizes of the curl at the heights ${and(NAMES)}, at five times. At no time may a dot lie above the curve b. Here the curve touches the highest dot. It may also lie higher.`];
}

// ---- a finite total and an infinite one ---------------------------------------------------------------
/** The integral from 0 to t of 1/√(1 − s) and of 1/(1 − s). */
export const totalOf = { root: (t) => 2 - 2 * Math.sqrt(1 - t), over: (t) => -Math.log(1 - t) };
function totals(p, lean) {
  need('totals', lean, 'IntegrableOn b (Ico 0 T)');
  const parts = [['root', (t) => 1 / Math.sqrt(1 - t), 'b(t) = 1/√(1 − t)'], ['over', (t) => 1 / (1 - t), 'b(t) = 1/(1 − t)']], ends = [0.75, 0.99, 0.9999];
  const body = parts.map(([k, f, name], i) => {
    const x0 = 18 + i * 162, X = (t) => x0 + t * 112, Y = (v) => 128 - v * 13, top = k === 'root' ? 1 - 1 / 64 : 1 - 1 / 8;
    return text(x0 + 62, 14, name, 'num') + `<path class="in" d="${curve(f, 0, top, X, Y)} L${n1(X(top))} ${Y(0)} L${n1(X(0))} ${Y(0)} Z"/>` + `<path class="line strong" d="${curve(f, 0, top, X, Y)}"/>` + lineTo([[X(0), 128], [X(1) + 14, 128]], 'line') + lineTo([[X(1), 22], [X(1), 128]], 'line dash') + text(X(0), 144, '0') + text(X(1), 144, 'T = 1')
      + ends.map((t, j) => text(x0 + 58, 166 + j * 18, `up to ${t}: ${dec(totalOf[k](t), 2)}`)).join('');
  }).join('');
  return [320, 208, `Two curves that rise without bound near T = 1. The total under the left one comes near 2. The total under the right one passes every number.`, body,
    `Two examples with T = 1. Both curves become as high as you like near T. The total under the left one stays below 2, so this b is allowed. The total under the right one grows past every number, so this b is not allowed. The lines under each curve give its total up to three times. The numbers are rounded.`];
}

export const spin = { paddle: { needs: ['axes'], draw: paddle }, roof: { needs: [], draw: roof }, totals: { needs: [], draw: totals } };
