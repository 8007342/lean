// Pictures for the cards about flows that are the same at every height (openspec/changes/human-proof-cards/design.md, section 4). The
// rules are those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the
// build. Each type gives [width, height, text alternative, drawing, caption].
import { and, dec, dot, lineTo, refuse, text, upTo } from './base.mjs';
import { arrow, need, place } from './spin.mjs';

const TAU = 2 * Math.PI, NU = 0.01, n1 = (v) => dec(v, 1);
/** The corkscrew that is carried in the second direction and slowed by friction: `drift` in lean/LeanBoard/HeightIndep/Test.lean. */
export const drift = (nu, t) => (x) => { const f = Math.exp(-4 * Math.PI ** 2 * nu * t), a = TAU * (x[1] - t); return [f * Math.sin(a), 1, f * Math.cos(a)]; };
/** The step h • single i s of the Lean, with i and s read from its text. All such steps in the text must be the same. */
export function step(type, lean) {
  const all = [...lean.matchAll(/x \+ h • EuclideanSpace\.single (\d) (\d+)/g)];
  if (!all.length || all.some((m) => m[1] !== all[0][1] || m[2] !== all[0][2])) refuse(type)('one step “x + h • EuclideanSpace.single …” is not in this Lean');
  return (x, h) => x.map((v, k) => (k === Number(all[0][1]) ? v + h * Number(all[0][2]) : v));
}

function lift(p, lean) {
  need('lift', lean, '(h : ℝ)');
  const go = step('lift', lean), x = [0.4, 1, 0.9], hs = [1, 0.5, -0.4], at = (y) => { const [a, b] = place(y); return [128 + 66 * a, 142 + 66 * b]; }, zero = [0, 0, 0], unit = (k, r) => zero.map((_, i) => (i === k ? r : 0));
  const axes = upTo(3).map((k) => { const [u, v] = at(unit(k, k ? 1.75 : 1.5)), [a, b] = at(unit(k, k ? 1.92 : 1.75)); return arrow(at(zero), [u, v], 'line') + text(n1(a), n1(b + 4), `x${'₁₂₃'[k]}`); }).join('');
  const pts = [[x, 'x'], ...hs.map((h) => [go(x, h), `h = ${String(h).replace('-', '−')}`])];
  const body = axes + lineTo([at(go(x, hs[0])), at(go(x, hs.at(-1)))], 'line dash') + pts.map(([y, s], i) => { const [a, b] = at(y); return dot(a, b, i ? 4 : 6) + text(n1(a + 12), n1(b + 5), s, i ? '' : 'num', 'start'); }).join('');
  return [320, 206, `A point x between three axes, and the points that three steps h reach from it: ${and(hs.map((h) => `(${go(x, h).map((v) => dec(v, 1)).join(', ')})`))}. The point x is (${x.join(', ')}).`, body,
    `The first axis comes towards you, the second goes to the right, the third goes up. From the point x we go by a number h along the direction that the Lean names. Three examples for h are shown. Any other real number is allowed too.`];
}

const WHEN = { start: { t: 0, lean: 'u₀ (x + h • EuclideanSpace.single' }, later: { t: 0.25, lean: 'v (x + h • EuclideanSpace.single' } };
/** Where the arrows begin: eight points along the second axis, and three heights. The flow does not depend on the first coordinate. */
export const PLACES = upTo(8).map((i) => [0.3, i / 8, 0]), HEIGHTS = [0.75, 0.3, 0];
function heights({ show }, lean) {
  const { t, lean: said } = WHEN[show]; need('heights', lean, said);
  const f = drift(NU, t), go = step('heights', lean), x0 = 64, y0 = (i) => 46 + i * 66;
  if (HEIGHTS.some((h) => PLACES.some((x) => f(go(x, h)).some((v, k) => Math.abs(v - f(x)[k]) > 1e-9)))) refuse('heights')('this flow is not the same after the step that the Lean names');
  const body = HEIGHTS.map((h, i) => text(6, y0(i) + 5, `h = ${h}`, '', 'start') + lineTo([[x0, y0(i)], [312, y0(i)]], 'off') + PLACES.map((x) => { const [, a, c] = f(go(x, h)), X = x0 + 236 * x[1]; return arrow([X, y0(i)], [X + 23 * a, y0(i) - 23 * c], 'line thick'); }).join('')).join('');
  // Seen from the front, so that an arrow points up exactly where the third component is above 0.
  const third = PLACES.map((x) => f(x)[2]);
  return [320, 216, `Eight arrows in a row, at the heights ${and(HEIGHTS.map(String))}. The three rows are the same. The third component goes from ${dec(Math.min(...third), 2)} to ${dec(Math.max(...third), 2)}.`, body,
    show === 'start' ? 'An example: the flow (sin 2πx₂, 1, cos 2πx₂). The arrows are the velocity at eight places, at three heights h. We look from the front, so the first component is not drawn. The water rises where an arrow points up. It falls where one points down.'
      : `The same example at the later time t = ${t}, with the viscosity ν = ${NU}. The pattern has moved to the right and has become a little weaker. The arrows are computed at the same eight places and three heights.`];
}
export const layered = { lift: { needs: [], draw: lift }, heights: { needs: ['show'], shows: Object.keys(WHEN), draw: heights } };
