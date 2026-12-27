// Pictures for the cards about an approximate flow as a certificate (openspec/changes/human-proof-cards/design.md, section 4). The rules
// are those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption].
import { and, curve, dec, dot, lineTo, refuse, ring, text, upTo } from './base.mjs';
import { column, lastTime } from './rest.mjs';
import { need } from './spin.mjs';

const PI = Math.PI, NU = 0.01, AT = 2, n1 = (v) => dec(v, 1), wave = (y, k = 1) => Math.sin(2 * PI * k * y);
/** How strong sliding layers are at the time t: in the exact flow, and in a rough copy that loses the same amount in every second. */
export const LAYERS = { exact: (nu, t) => Math.exp(-4 * PI ** 2 * nu * t), rough: (nu, t) => 1 - 4 * PI ** 2 * nu * t };
/** The terms of the residual at the height 1/4, where the layers are fastest. They carry nothing along, and the pressure is 0. */
export const terms = (nu, t, kind) => { const c = 4 * PI ** 2 * nu, change = kind === 'exact' ? -c * LAYERS.exact(nu, t) : -c, rub = c * LAYERS[kind](nu, t); return { change, carried: 0, rub, push: 0, all: change + rub }; };
/** The two parts of `size` for the difference a sin 2πky: from the values and from the slopes. */
export const sizeOf = (a, k) => ({ values: a ** 2 / 2, slopes: (a * 2 * PI * k) ** 2 / 2 });
/** The bounds for three crossed waves of strength a, viscosity 1, as in lean/LeanBoard/Certificate/Example.lean, rounded up. */
export function bounds(a) {
  const up = (v, d) => Math.ceil(v * d - 1e-9) / d, E = 1.5 * a * a;
  return { G: up(2 * PI * a, 10), H: up(4 * PI ** 2 * a, 1), R: missedBy(a, 0), E, T: (Math.floor(50 * E + 1e-9) + 1) / 100 };
}
/** The integral over the box of the squared residual of these waves at the time t. */
export const missedBy = (a, t) => 3 * PI ** 2 * (a * Math.exp(-4 * PI ** 2 * t)) ** 4;
const STRENGTH = 0.3;
/** The numbers of the Lean example, and what the Lean text of the card makes of them. */
export const EXAMPLE = { G: 1.9, H: 12, R: 1 / 3, T: 0.07 };
export function rule(type, lean) {
  const m = lean.replace(/\s+/g, ' ').match(/Real\.exp \(\((\d+) \* G \+ (\d+) \* H \+ nu\) \* T\) \* \(size \(fun x => u₀ x - w x 0\) \+ (\d+) \* R \/ nu \* T\) < (\d+) \* nu \^ 2/);
  if (!m) refuse(type)('the inequality “Real.exp ((4 * G + 2 * H + nu) * T) * (size (fun x => u₀ x - w x 0) + 3 * R / nu * T) < 16 * nu ^ 2” is not in this Lean');
  const [g, h, r, most] = m.slice(1).map(Number), factor = ({ G, H }, nu, T) => Math.exp((g * G + h * H + nu) * T), missed = ({ R, T }, nu) => (r * R * T) / nu;
  return { g, h, r, factor, missed, left: (b, nu, start = 0) => factor(b, nu, b.T) * (start + missed(b, nu)), allowed: (nu) => most * nu ** 2 };
}
const frame = (X, y, end) => lineTo([[X(0), y(1) - 6], [X(0), y(0)], [X(end) + 12, y(0)]], 'line');

function beside(_, lean) {
  need('beside', lean, 'structure IsApprox', 'divergence (w · t) x = 0');
  const [e, r] = ['exact', 'rough'].map((k) => LAYERS[k](NU, AT)), X = (t) => 34 + 88 * t, y = (v) => 262 - 84 * v;
  return [320, 286, `Sliding layers at the time ${AT}: exact, approximate, and the difference. The strengths are ${dec(e)}, ${dec(r)} and ${dec(e - r)}. Below, both strengths over the time.`,
    column(56, 'exact', (h) => e * wave(h), 70) + column(160, 'approximate', (h) => r * wave(h), 70) + column(264, 'difference', (h) => (e - r) * wave(h), 70)
    + frame(X, y, 2.5) + `<path class="line strong" d="${curve((t) => LAYERS.exact(NU, t), 0, 2.4, X, y, 50)}"/>` + lineTo([[X(0), y(1)], [X(2.4), y(LAYERS.rough(NU, 2.4))]], 'line dash') + text(X(0) - 6, y(1) + 5, '1', '', 'end') + text(n1(X(1.7)), n1(y(0.62)), 'exact', 'num', 'start') + text(n1(X(1.35)), n1(y(0.2)), 'approximate', '', 'end') + text(X(0), 280, '0') + text(X(1), 280, 't = 1') + text(X(2), 280, 't = 2'),
    `An example: layers that slide and are slowed by friction, with ν = ${NU}. Above, the time is ${AT}. Below is their strength over time. The approximate flow follows a straight line, as after one rough step of a computer.`];
}
function missed(_, lean) {
  need('missed', lean, 'derivWithin (w x ·) (Icc 0 T) t + fderiv ℝ (w · t) x (w x t) - nu • Δ (w · t) x + gradient (q · t) x');
  const [e, r] = ['exact', 'rough'].map((k) => terms(NU, AT, k)), rows = [['change', 'change'], ['carried', 'carried'], ['friction', 'rub'], ['pressure', 'push'], ['together', 'all']], U = 110;
  const part = (x0, t) => rows.map(([, k], i) => { const y = 34 + i * 30 + (i === 4 ? 8 : 0), v = t[k]; return `<path class="line dash" d="M${x0} ${y - 6} V${y + 14}"/>` + (Math.abs(v) > 1e-9 ? `<rect class="${i === 4 ? 'hit' : 'in'}" x="${n1(Math.min(x0, x0 + U * v))}" y="${y - 4}" width="${n1(Math.abs(U * v))}" height="16"/>` : '') + text(x0 + (v > 1e-9 ? U * v + 8 : 8), y + 9, Math.abs(v) < 1e-9 ? '0' : dec(v, 2), i === 4 ? 'num' : '', 'start'); }).join('');
  if (Math.abs(e.all) > 1e-12 || Math.abs(r.all) < 0.1) refuse('missed')('the exact flow must miss nothing, and the other one something');
  return [320, 190, `The four terms at one place, for the exact and for the approximate flow. Together they are 0 for the exact one and ${dec(r.all, 2)} for the other.`, text(142, 14, 'exact', 'num') + text(258, 14, 'approximate', 'num') + rows.map(([s], i) => text(8, 43 + i * 30 + (i === 4 ? 8 : 0), s, i === 4 ? 'num' : '', 'start')).join('') + '<path class="off" d="M4 150 H316"/>' + part(134, e) + part(250, r),
    `The same layers at the time ${AT}, at the height where they are fastest. For the exact flow the terms cancel. For the approximate one, ${dec(r.all, 2)} is left over. These layers carry nothing along, and their pressure is 0.`];
}
function sized(_, lean) {
  need('sized', lean, '‖u x‖ ^ 2) +', '‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2');
  const a = 0.1, all = [1, 4].map((k, i) => ({ k, x0: 176 + i * 92, ...sizeOf(a, k) }));
  return [320, 212, `Two differences of the same height, one with a wide wave and one with four fine waves. Their sizes are ${and(all.map((s) => dec(s.values + s.slopes, 2)))}.`,
    all.map((s, i) => column(s.x0, i ? 'fine waves' : 'one wave', (y) => a * wave(y, s.k), 300, { cls: 'line' }) + text(s.x0, 164, dec(s.values), '') + text(s.x0, 184, dec(s.slopes)) + text(s.x0, 206, dec(s.values + s.slopes), 'num')).join('') + [['from the values', 164, ''], ['from the slopes', 184, ''], ['size', 206, 'num']].map(([s, y, c]) => text(8, y, s, c, 'start')).join(''),
    `Two differences between flows, both at most ${a} at every height. The size counts the slopes too. So the fine waves have a much larger size, although the speeds are as close.`];
}
const ROOFS = {
  steep: { lean: '∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G', name: 'steepness of w', bound: 'G', of: (s) => 2 * PI * STRENGTH * Math.abs(Math.cos(2 * PI * s)) },
  bent: { lean: '∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (fderiv ℝ (w · t)) x‖ ≤ H', name: 'how fast the slope of w changes', bound: 'H', of: (s) => 4 * PI ** 2 * STRENGTH * Math.abs(Math.sin(2 * PI * s)) },
};
function roofs({ show }, lean) {
  const R = ROOFS[show], top = EXAMPLE[R.bound]; need('roofs', lean, R.lean);
  const times = [0, 0.02, 0.07].map((t) => ({ t, f: (s) => Math.exp(-4 * PI ** 2 * t) * R.of(s) })), most = Math.max(...upTo(1001).map((i) => times[0].f(i / 1000))), X = (s) => 34 + 206 * s, y = (v) => 142 - (104 * v) / top;
  if (most > top) refuse('roofs')(`${R.bound} = ${top} is too small`);
  return [320, 166, `Three curves, for the times ${and(times.map((p) => String(p.t)))}, all below one line ${R.bound} = ${top}. The highest value is about ${dec(most, 2)}.`, text(8, 14, R.name, '', 'start') + frame(X, (v) => y(v * top), 1) + times.map((p, i) => `<path class="line${i ? '' : ' thick'}" d="${curve(p.f, 0, 1, X, y, 160)}"/>`).join('') + lineTo([[X(0), y(top)], [X(1) + 8, y(top)]], 'line dash') + text(252, n1(y(top) + 5), `${R.bound} = ${top}`, 'num', 'start') + text(X(0) - 6, y(0) + 5, '0', '', 'end') + text(X(0.5), 160, 'places on a diagonal of the box'),
    `The numbers of our Lean example: three crossed waves of strength 0.3. The thick curve is the time 0. The others are the times 0.02 and 0.07, when the waves have faded. The largest value is ${dec(most, 2)}.`];
}
/** The slope of a sin 2πky at the middle of the parts that a grid of 2k points sees. */
export const seen = (k, a = 0.1) => ({ slope: (s) => Math.abs(2 * PI * k * a * Math.cos(2 * PI * k * s)), grid: upTo(2 * k).map((j) => (2 * j + 1) / (4 * k)) });
function gaps(_, lean) {
  need('gaps', lean, '∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G'); const { slope, grid } = seen(4), top = slope(0), X = (s) => 16 + 288 * s, y = (v) => 96 - (70 * v) / top;
  if (grid.some((s) => slope(s) > 1e-9)) refuse('gaps')('the grid sees the slope');
  return [320, 122, `A curve with eight valleys. All ${grid.length} grid points lie in the valleys, where the value is 0. Between them it rises to ${dec(top, 1)}.`, text(8, 14, 'steepness, and what a grid sees', '', 'start') + `<path class="line thick" d="${curve(slope, 0, 1, X, y, 240)}"/>` + lineTo([[X(0), y(0)], [X(1), y(0)]], 'off') + grid.map((s) => dot(X(s), y(0), 4)).join('') + text(160, 116, `${grid.length} grid points: 0 at each of them`),
    `Why it must be every place. This flow is a wave with height 0.1, repeated 4 times in the box. At the ${grid.length} grid points its steepness is 0. Between them it is up to ${dec(top, 1)}.`];
}
function leftover(_, lean) {
  need('leftover', lean, '‖residual nu T w q x t‖ ^ 2 ≤ R'); const { R, T } = EXAMPLE, f = (t) => missedBy(STRENGTH, t), X = (t) => 34 + (206 * t) / T, y = (v) => 124 - (92 * v) / R;
  if (f(0) > R) refuse('leftover')('R is too small');
  return [320, 150, `A curve that falls from ${dec(f(0), 2)} to nearly 0 between the times 0 and ${T}. It stays below the line R = 1/3.`, text(8, 14, 'total of the squared residual', '', 'start') + frame(X, (v) => y(v * R), T) + `<path class="line strong" d="${curve(f, 0, T, X, y, 60)}"/>` + lineTo([[X(0), y(R)], [X(T) + 8, y(R)]], 'line dash') + text(252, n1(y(R) + 5), 'R = 1/3', 'num', 'start') + text(X(0), 142, '0') + text(X(T), 142, `t = ${T}`),
    `The Lean example again. Each wave fades by itself there, and the flow forgets that the waves push each other. That is what it misses. The total is ${dec(f(0), 2)} at the start, and one R serves for all these times.`];
}
function swells(_, lean) {
  const r = rule('swells', lean), T = EXAMPLE.T, all = [0.3, 0.6, 1].map((a) => ({ a, ...bounds(a) })).map((b) => ({ ...b, f: (t) => r.factor(b, 1, t) })), top = 100, X = (t) => 34 + (206 * t) / T, y = (v) => 142 - (112 * v) / top;
  if (all[0].G !== EXAMPLE.G || all[0].H !== EXAMPLE.H) refuse('swells')('the bounds are not those of the Lean example');
  const end = (b) => { let t = T; while (b.f(t) > top) t -= T / 2000; return t; }, whole = (v) => (v < 20 ? n1(v) : String(Math.round(v)));
  return [320, 246, `The factor over the time from 0 to ${T}, for waves of strength ${and(all.map((b) => String(b.a)))}. At the end it is about ${and(all.map((b) => whole(b.f(T))))}.`, text(8, 14, 'the factor', '', 'start') + frame(X, (v) => y(v * top), T) + all.map((b) => `<path class="line strong" d="${curve(b.f, 0, end(b), X, y, 80)}"/>`).join('') + text(X(0) - 4, y(top) + 5, String(top), '', 'end') + text(X(0) - 6, y(0) + 5, '0', '', 'end') + text(250, n1(y(all[0].f(T)) + 5), 'a = 0.3', '', 'start') + text(250, n1(y(all[1].f(T)) + 5), 'a = 0.6', '', 'start') + text(n1(X(end(all[2])) - 8), n1(y(top) + 14), 'a = 1', '', 'end') + text(X(T), 160, `t = ${T}`)
    + [['strength', 46], ['G', 118], ['H', 176], ['factor', 256]].map(([s, x]) => text(x, 184, s, 'num')).join('') + all.map((b, i) => text(46, 204 + 18 * i, String(b.a)) + text(118, 204 + 18 * i, String(b.G)) + text(176, 204 + 18 * i, String(b.H)) + text(256, 204 + 18 * i, whole(b.f(T)))).join(''),
    `How much an error can grow at most by the time ${T}, with ν = 1. The waves are those of the Lean example, with three strengths. Steeper waves have a larger G and H, and the factor explodes.`];
}
function room(_, lean) {
  const r = rule('room', lean), rows = [{ a: 0.3, ...EXAMPLE }, { ...bounds(0.4), a: 0.4 }].map((b) => ({ ...b, left: r.left(b, 1) })), most = r.allowed(1), X = (v) => 12 + (196 * Math.min(v, 1.5 * most)) / (1.5 * most);
  if (!(rows[0].left < most && rows[1].left > most)) refuse('room')('one example must pass, and the other one not');
  const show = (v) => (v < 10 ? dec(v, 2) : String(Math.round(v)));
  return [320, 206, `Two bars beside the allowed number ${most}. For strength 0.3 the left side is ${show(rows[0].left)}, which is less. For strength 0.4 it is ${show(rows[1].left)}, which is more.`,
    rows.map((b, i) => { const y = 40 + i * 62, ok = b.left < most; return text(8, y - 8, `strength ${b.a}: left side ${show(b.left)}`, 'num', 'start') + `<rect class="${ok ? 'in' : 'out'}" x="12" y="${y}" width="${n1(X(b.left) - 12)}" height="18"/>` + text(222, y + 14, ok ? 'it passes' : 'no answer', '', 'start'); }).join('') + rows.map((_, i) => lineTo([[X(most), 36 + i * 62], [X(most), 62 + i * 62]], 'line strong')).join('') + text(X(most), 140, `${most} allowed`, 'num') + text(8, 176, 'allowed for', '', 'start') + [[1, 116], [0.5, 190], [0.1, 268]].map(([nu, x]) => text(x, 176, `ν = ${nu}`) + text(x, 196, String(Number(r.allowed(nu).toFixed(2))), 'num')).join(''),
    `Waves of two strengths, with ν = 1. In both, w starts exactly right, so only R counts. For strength 0.4 the left side is too large. That is no sign of trouble: the theorem then gives no answer.`];
}
function until(_, lean) {
  const { at } = lastTime('until', lean); need('until', lean, 'IsApprox T w q'); const { E } = bounds(STRENGTH), late = Number(at(E, 1).toFixed(4)), T = EXAMPLE.T, end = 0.1, X = (t) => 14 + (276 * t) / end; if (late >= T) refuse('until')('T is too early');
  return [320, 142, `Two lines of time. The approximate flow guards the times from 0 to ${T}. After the time ${late}, trouble cannot begin. The two stretches overlap.`,
    text(8, 18, 'the exact flow is held close to w', 'num', 'start') + lineTo([[X(0), 36], [X(T), 36]], 'line strong') + dot(X(0), 36) + dot(X(T), 36) + text(n1(X(T)), 56, `T = ${T}`) + text(8, 86, 'trouble cannot begin', 'num', 'start') + lineTo([[X(0), 104], [X(late), 104]], 'line dash') + lineTo([[X(late), 104], [306, 104]], 'line strong') + ring(X(late), 104) + text(X(0), 124, '0') + text(n1(X(late)), 124, String(late)) + text(308, 124, 't', 'num'),
    `The Lean example, with ν = 1 and E = ${E.toFixed(3)}. Then E/(2ν³) is ${late}. After that time trouble cannot begin, by another theorem on this site. So the approximate flow is needed only a little longer than that.`];
}
export const certificate = {
  beside: { needs: [], draw: beside }, missed: { needs: [], draw: missed }, sized: { needs: [], draw: sized }, roofs: { needs: ['show'], shows: Object.keys(ROOFS), draw: roofs }, gaps: { needs: [], draw: gaps },
  leftover: { needs: [], draw: leftover }, swells: { needs: [], draw: swells }, room: { needs: [], draw: room }, until: { needs: [], draw: until },
};
