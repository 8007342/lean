// Pictures about functions: the zeros of zeta, a function that is continued, one that is zero far away, a harmonic one; and the order of
// "there is" and "for every".
import { and, cell, curve, dec, dot, near, refuse, ring, text, upTo } from './base.mjs';
import { ZEROS_TO, zerosNear } from './zeta.mjs';

const RIGHT = 'riemannZeta s = 0 ∧ 1 / 2 ≤ s.re', NEAR = '|s.im - T| ≤ 1 / 2}', ZEROS = { zeta: ['riemannZeta s = 0'], right: [RIGHT], window: [NEAR], finite: [RIGHT, `${NEAR}.Finite`], count: [RIGHT, `${NEAR}.ncard`] };
function strip({ T, show }) {
  if (!(typeof T === 'number' && T >= 13 && T <= ZEROS_TO)) refuse('zeros')(`"T" must be a number from 13 to ${ZEROS_TO}`);
  const X = (re) => 84 + re * 104, Y = (im) => 124 - (im - T) * 36, seen = zerosNear(T, 2.9), inside = zerosNear(T, 0.5), set = show === 'finite' || show === 'count', win = set || show === 'window', right = set || show === 'right';
  if (win && !inside.length) refuse('zeros')(`there is no zero in the window at T = ${T}: take another T`);
  if (!seen.length) refuse('zeros')(`there is no zero near T = ${T}`);
  const body = (right ? `<rect class="in" x="${X(0.5)}" y="16" width="${318 - X(0.5)}" height="212"/>` : '') + (win ? `<rect class="hit" x="${set ? X(0.5) : 58}" y="${Y(T + 0.5)}" width="${318 - (set ? X(0.5) : 58)}" height="36"/>` : '')
    + [0, 0.5, 1].map((re) => `<path class="line${re === 0.5 ? '' : ' dash'}" d="M${X(re)} 16 V228"/>${text(X(re), 246, re === 0.5 ? '½' : re, 'num')}`).join('') + text(X(1.45), 246, 'Re s') + (win ? [[T + 0.5, 'T + ½'], [T - 0.5, 'T − ½']].map(([v, s]) => text(28, Y(v) + 5, s, 'num')).join('') : text(36, Y(T) + 5, `T = ${T}`, 'num'))
    + seen.map((t) => (!win || inside.includes(t) ? dot(X(0.5), Y(t)) : ring(X(0.5), Y(t))) + text(X(0.5) - 9, Y(t) + 5, dec(t, 2), 'num', 'end')).join('');
  const list = (l) => and(l.map((t) => dec(t, 2))), many = inside.length === 1 ? 'One zero is' : `${inside.length} zeros are`;
  const words = { zeta: `A part of the complex plane, near height ${T}. The dots are zeros of ζ, with their imaginary parts beside them. We computed them, and found no others in this part.`,
    right: 'The shaded half begins at the line Re s = ½, and the line belongs to it. It goes on to the right without end. The zeros in this part lie on the line, so they are taken.',
    window: `Here T = ${T}. The marked window goes from ${near(T - 0.5)} to ${near(T + 0.5)}, and both ends belong to it. ${many} in it, at height ${list(inside)}.`,
    finite: `Here T = ${T}. The marked part is where both conditions hold. It goes on to the right without end. ${inside.length === 1 ? 'It holds one zero' : `It holds ${inside.length} zeros`}, and they are finitely many.`,
    count: `Here T = ${T}. ${many} in the marked part, at the heights ${list(inside)}. The empty dots are zeros outside the window, and they are not counted.` }[show];
  return [320, 254, `The zeros near height ${T} are at ${list(seen)}, all with real part one half.${win ? ` In the window: ${list(inside)}.` : ''}`, body, words];
}

// The example that is continued, with a = 0; `bend` is smooth, and 0 up to a.
export const wave = (x) => 1 + 0.6 * Math.sin(1.4 * x), bend = (x) => (x > 0 ? 2 * Math.exp(-1 / x) : 0), root = (x) => Math.sqrt(-x), slope = (x) => -1 / (2 * Math.sqrt(-x));
const CURVES = { before: 'ContDiffOn ℝ ∞ f (Iio a)', root: 'Tendsto (iteratedDeriv k f) (𝓝[<] a)', limit: 'Tendsto (iteratedDeriv k f) (𝓝[<] a) (𝓝 l)', one: 'ContDiff ℝ ∞ g', two: 'EqOn g f (Iio a)' };
function continued({ show }) {
  if (show === 'root') {
    const X = (cx) => (x) => cx + x * 34, P = X(144), Q = X(304), up = (v) => 126 - v * 50, down = (v) => 26 - v * 24;
    return [320, 176, 'On the left the root of −x, which tends to 0. On the right its derivative, which falls below every number.', `<path class="line" d="M8 126 H158 M168 26 H318"/><path class="line dash" d="M144 16 V140 M304 16 V140"/>` + `<path class="line strong" d="${curve(root, -4, 0, P, up)}"/><path class="line strong" d="${curve(slope, -4, -0.0115, Q, down)}"/>` + ring(144, 126) + text(80, 168, 'f(x) = √(−x)', 'num') + text(240, 168, 'its derivative', 'num') + text(144, 154, 'a') + text(304, 154, 'a'),
      `Here a = 0. On the left f tends to 0. On the right is f′: it is ${dec(slope(-0.01), 0)} at −0.01 and ${dec(slope(-0.0001), 0)} at −0.0001, so it has no limit. The condition excludes this f.`];
  }
  const X = (x) => 160 + x * 48, Y = (v) => 132 - v * 46, end = [X(0), Y(wave(0))], g1 = show === 'one' || show === 'two', far = 3;
  const body = `<path class="line" d="M6 ${Y(0)} H314"/><path class="line dash" d="M160 14 V${Y(0)}"/>` + text(160, 152, 'a', 'num') + `<path class="line strong" d="${curve(wave, -3.1, 0, X, Y)}"/>` + text(X(-2.6), Y(wave(-2.6)) - 14, show === 'one' ? 'g' : show === 'two' ? 'f and g' : 'f', 'num')
    + (g1 ? `<path class="line strong" d="${curve(wave, 0, far, X, Y)}"/>` : '') + (show === 'two' ? `<path class="line strong dash" d="${curve((x) => wave(x) + bend(x), 0, 2.6, X, Y)}"/>` + text(X(2.85), Y(wave(2.6)) + 24, 'one g', 'num') + text(X(-0.15), Y(2.3), 'another g', 'num', 'end') : '')
    + (show === 'limit' ? `<path class="line dash" d="M160 ${end[1]} H300"/>` + text(308, end[1] + 5, 'l', 'num') + `<path class="line" d="M70 168 H148 M140 163 L149 168 L140 173"/>` + text(62, 172, 'x', 'num') : '') + (g1 ? '' : ring(...end));
  const words = { before: 'An example. The function f is smooth at every x before a. The empty dot says that nothing is asked at a itself. After a nothing is drawn, because nothing is asked there.',
    limit: 'The case k = 0, for one example. As x comes closer to a from the left, f(x) comes closer to the number l. The other side of a plays no part.',
    one: 'An example of g. It is defined on the whole line, and it is smooth before a, at a and after a.',
    two: 'Two examples of g. Before a, both are equal to f. After a they are different, and both are smooth. The claim asks for one such g, and it does not say which.' }[show];
  return [320, show === 'limit' ? 182 : 162, { before: 'A curve that ends at a with an empty dot.', limit: 'A curve that comes closer to the height l from the left of a.', one: 'A smooth curve on the whole line.', two: 'One curve before a that goes on in two ways after a.' }[show], body, words];
}

export const bump = (r, R) => (Math.abs(r) < R ? (1 - (r / R) ** 2) ** 2 : 0), gauss = (r) => Math.exp(-r * r);
function far({ radius: R, show }) {
  if (!(typeof R === 'number' && R >= 1 && R <= 3)) refuse('bump')('"radius" must be a number from 1 to 3');
  const wide = show === 'power', Y = (v) => 100 - v * 76, half = wide ? 146 : 70, X = (cx) => (x) => cx + (x / (R * 1.5)) * half, P = X(wide ? 160 : 78), Q = X(242), span = R * 1.5, u = (r) => bump(r, R), at = R / 2;
  const axis = (cx, F) => `<path class="line" d="M${cx - half - 4} 100 H${cx + half + 4}"/>${[-R, 0, R].map((v) => `<path class="line" d="M${F(v)} 96 V104"/>${text(F(v), 120, String(v).replace('-', '−'))}`).join('')}`;
  if (wide) return [320, 130, `|u| and its sixth power, for a field that is zero outside radius ${R}.`, `<path class="in" d="${curve((r) => u(r) ** 6, -span, span, P, Y)} Z"/><path class="line strong dash" d="${curve(u, -span, span, P, Y)}"/>` + axis(160, P) + text(P(R * 0.62), Y(0.62), '|u|', 'num', 'start') + text(160, 84, '|u|⁶', 'num'),
    `|u| along a line through the centre is dashed, and |u|⁶ is the shaded shape. At distance ${near(at)} from the centre |u| is ${near(u(at))}, and |u|⁶ is ${near(u(at) ** 6)}. The integral adds up |u|⁶ over all of space.`];
  return [320, 154, `On the left a field that is zero from distance ${R} on. On the right one that is never zero.`, axis(78, P) + axis(242, Q) + `<path class="line strong" d="${curve(u, -span, span, P, Y)}"/><path class="line strong" d="${curve(gauss, -span, span, Q, Y)}"/>` + text(78, 146, 'allowed', 'num') + text(242, 146, 'not allowed', 'num'),
    `The length |u| along a line through the centre. On the left it is exactly 0 from distance ${R} on. On the right it is e^(−|x|²). At distance ${R} that is still ${near(gauss(R))}, and it is 0 nowhere.`];
}

/** Second derivatives of x₁² − x₂² at a point, from its values. */
export const saddleAt = ([p, q], h = 0.5) => { const f = (x, y) => x * x - y * y; return [(f(p + h, q) + f(p - h, q) - 2 * f(p, q)) / (h * h), (f(p, q + h) + f(p, q - h) - 2 * f(p, q)) / (h * h)]; };
function saddle({ at }) {
  if (!Array.isArray(at) || at.length !== 2 || at.some((v) => !Number.isInteger(v) || Math.abs(v) > 2)) refuse('saddle')('"at" must be two whole numbers from −2 to 2');
  const [p, q] = at, [a, b] = saddleAt(at), v = p * p - q * q, s = (n) => String(n).replace('-', '−'), Y = (d) => 74 - d * 24, X = (cx) => (t) => cx + t * 42;
  if (a + b !== 0) refuse('saddle')('the two second derivatives do not add up to 0');
  return [320, 172, `Along x₁ the graph curves up, with second derivative ${s(a)}. Along x₂ it curves down, with ${s(b)}.`, `<path class="off" d="M8 74 H152 M168 74 H312"/><path class="line strong" d="${curve((t) => (p + t) ** 2 - q * q - v - 2 * p * t, -1.55, 1.55, X(80), Y)}"/><path class="line strong" d="${curve((t) => p * p - (q + t) ** 2 - v + 2 * q * t, -1.55, 1.55, X(240), Y)}"/>` + dot(80, 74) + dot(240, 74) + text(80, 146, 'along x₁') + text(240, 146, 'along x₂') + text(80, 165, s(a), 'num') + text(240, 165, s(b), 'num'),
    `The function x₁² − x₂² near the point (${s(p)}, ${s(q)}). Each curve shows how it bends in one direction, without its slope. The second derivatives are ${s(a)} and ${s(b)}, and their sum is ${a + b}.`];
}

function oneforall({ letter, over, examples }, lean) {
  const no = refuse('oneforall'), alone = (s) => `(?<![\\p{L}])${s}(?![\\p{L}])`;
  if (![letter, over].every((s) => /^\p{L}$/u.test(s))) no('"letter" and "over" must each be one letter');
  if (!new RegExp(`∃[^,∀]*${alone(letter)}[^,∀]*,\\s*∀[^,]*?${alone(over)}`, 'u').test(lean)) no(`“∃ ${letter} …, ∀ ${over}” is not in this Lean`);
  if (!Array.isArray(examples) || examples.length !== 3 || examples.some((s) => typeof s !== 'string' || !s || s.length > 11)) no('"examples" must be three short texts, up to 11 letters');
  const cx = (i) => 58 + i * 102, w = 92, low = (y) => examples.map((s, i) => cell(cx(i) - w / 2, y, w, 32, s, 'in')).join('');
  return [320, 238, `Above, one ${letter} for all three examples. Below, each example has its own ${letter}.`, text(6, 16, `the claim: one ${letter} for every ${over}`, 'num', 'start') + cell(cx(1) - 24, 26, 48, 32, letter, 'hit') + upTo(3).map((i) => `<path class="line" d="M${cx(1)} 58 L${cx(i)} 78"/>`).join('') + low(78)
    + `<path class="off" d="M4 124 H316"/>` + text(6, 146, `not the claim: a ${letter} for each ${over}`, '', 'start') + upTo(3).map((i) => cell(cx(i) - 24, 156, 48, 30, `${letter}${'₁₂₃'[i]}`, 'out') + `<path class="line" d="M${cx(i)} 186 V200"/>`).join('') + low(200),
    `Above is the order in the Lean: first ${letter}, then every ${over}. The same ${letter} must serve them all. Below is the other order, where ${letter} may change with ${over}.`];
}

export const analysis = {
  zeros: { needs: ['T', 'show'], shows: Object.keys(ZEROS), about: (p) => ZEROS[p.show], draw: strip },
  curve: { needs: ['show'], shows: Object.keys(CURVES), about: (p) => [CURVES[p.show]], draw: continued },
  bump: { needs: ['radius', 'show'], shows: ['support', 'power'], about: (p) => [p.show === 'power' ? '‖u x‖ ^ 6' : 'HasCompactSupport u'], draw: far },
  saddle: { needs: ['at'], about: () => ['Δ f x = 0'], draw: saddle },
  oneforall: { needs: ['letter', 'over', 'examples'], draw: oneforall },
};
