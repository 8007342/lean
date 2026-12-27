// Pictures for the cards about the film of a flow run backwards (openspec/changes/human-proof-cards/design.md, section 4). The rules are
// those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption].
import { and, curve, dec, dot, lineTo, refuse, text, upTo } from './base.mjs';
import { FLOWS, wavePressure } from './flows.mjs';
import { arrow, need } from './spin.mjs';

const PI = Math.PI, NU = 0.01, n1 = (v) => dec(v, 1), GIVEN = 'PeriodicSolutionOn (Icc 0 T) 0 u₀ v p', FILM = '(fun x t => -v x (T - t)) (fun x t => p x (T - t))';
/** Layers that a wind of speed 1 carries upwards, without friction: `drift` in lean/LeanBoard/PlaneSpin/Attack.lean. */
export const drift = (x, y, t) => [Math.sin(2 * PI * (y - t)), 1];
/** A leaf that this flow carries, from the place (0.1, 0.2) at the time 0. */
export const leaf = (t) => [0.1 + Math.sin(0.4 * PI) * t, 0.2 + t];
/** The film of a flow, or of anything else in time, run backwards; for a velocity, turned as well. */
export const backwards = (v, T) => (x, y, t) => v(x, y, T - t).map((a) => -a);
/** Crossed waves that a wind of speed 1 carries to the right, and their pressure: a flow without friction that changes in time. */
export const carried = (x, y, t) => { const [a, b] = FLOWS.waves(x - t, y); return [a + 1, b]; };
export const carriedPressure = (x, y, t) => wavePressure(x - t, y);
const EPS = 1e-4, d = (f, a) => (f(a + EPS) - f(a - EPS)) / (2 * EPS);
/** The terms of the second coordinate of the equation without friction at a place and a time: change, carried, push of the pressure. */
export function balance(v, p, [x, y, t]) {
  const [a, b] = v(x, y, t); return { change: d((s) => v(x, y, s)[1], t), carried: a * d((s) => v(s, y, t)[1], x) + b * d((s) => v(x, s, t)[1], y), push: -d((s) => p(x, s, t), y) };
}
export const left = (nu, t) => Math.exp(-4 * PI ** 2 * nu * t);

export const T = 0.5, FRAMES = upTo(5).map((i) => (T * i) / 4), W = 56, name = (t) => ['0', '1/8', '1/4', '3/8', '1/2'][Math.round(t * 8)];
// One strip of film: five pictures with arrows for the velocity and a dot for the leaf. The small boxes are the holes of the film.
export function strip(y0, v, at) {
  return FRAMES.map((t, i) => { const x0 = 6 + 62 * i, P = ([x, y]) => [x0 + W * x, y0 + W * (1 - y)], [lx, ly] = P(at(t));
    return `<rect class="off" x="${x0}" y="${y0}" width="${W}" height="${W}"/>` + upTo(5).flatMap((k) => [y0 - 7, y0 + W + 3].map((y) => `<rect class="off" x="${x0 + 3 + 11 * k}" y="${y}" width="6" height="4"/>`)).join('')
      + [0.2, 0.5, 0.8].flatMap((x) => [0.12, 0.31, 0.5, 0.69, 0.88].map((y) => { const [px, py] = P([x, y]), [a, b] = v(x, y, t); return Math.hypot(px - lx, py - ly) < 9 ? '' : arrow([px - 4 * a, py + 4 * b], [px + 4 * a, py - 4 * b], 'line'); })).join('') + dot(n1(lx), n1(ly), 4.5); }).join('');
}
export const under = (y, names) => names.map((s, i) => text(6 + 62 * i + W / 2, y, s)).join('');
function strips({ show }, lean) {
  need('strips', lean, GIVEN); const one = `${text(6, 14, 'the film', 'num', 'start')}${strip(32, drift, leaf)}${under(112, FRAMES.map((t) => `t = ${name(t)}`))}`;
  if (show === 'given') return [320, 122, `Five pictures of a flow, from the time 0 to the time ${name(T)}. Arrows show the velocity. A leaf moves up and to the right.`, one, `An example with T = ${name(T)}: a wind blows upwards and carries layers along. The arrows are the velocity. The dot is a leaf in the flow. The arrows change from picture to picture.`];
  need('strips', lean, FILM); const back = backwards(drift, T);
  return [320, 254, `Two strips of film. Above, the times go from 0 to ${name(T)}, and a leaf moves up. Below, the same pictures stand in the opposite order, with all arrows turned, and the leaf moves down.`,
    one + text(6, 144, 'run backwards: the times that it shows', 'num', 'start') + strip(162, back, (t) => leaf(T - t)) + under(242, FRAMES.map((t) => name(T - t))),
    `The same example with T = ${name(T)}. Below, the time t runs again from 0 to ${name(T)}. But its picture shows the time T − t. The leaf goes back along its way, and it follows the arrows again.`];
}
function frame(x0, v, p, t, title) {
  const w = 138, y0 = 26, X = (x) => x0 + w * x, Y = (y) => y0 + w * (1 - y), grid = upTo(6).map((i) => (i + 0.5) / 6), fine = upTo(80).flatMap((i) => upTo(80).map((j) => [(i + 0.5) / 80, (j + 0.5) / 80])).filter(([x, y]) => x > 0.08 && x < 0.92 && y > 0.08 && y < 0.92);
  const top = fine.reduce((a, b) => (p(...b, t) > p(...a, t) + 1e-9 ? b : a)), low = fine.reduce((a, b) => (p(...b, t) < p(...a, t) - 1e-9 ? b : a)), marks = [[top, 'high'], [low, 'low']];
  return { top, low, svg: text(x0 + w / 2, 14, title, 'num') + `<rect class="off" x="${x0}" y="${y0}" width="${w}" height="${w}"/>` + grid.flatMap((x) => grid.map((y) => { const [a, b] = v(x, y, t), k = 5; return marks.some(([[mx, my]]) => Math.abs(X(mx) - X(x)) < 24 && Math.abs(Y(my) - Y(y)) < 14) ? '' : arrow([X(x) - k * a, Y(y) + k * b], [X(x) + k * a, Y(y) - k * b], 'line'); })).join('') + marks.map(([[x, y], s]) => text(X(x), n1(Y(y) + 5), s, 'num')).join('') };
}
function turns({ show }, lean) {
  const last = show === 'last', t = last ? 0 : 0.125, end = 0.375; need('turns', lean, last ? '(fun x => -v x T)' : FILM);
  const a = frame(8, carried, carriedPressure, end - t, last ? 'last picture' : 'time T − t'), b = frame(174, backwards(carried, end), (x, y, s) => carriedPressure(x, y, end - s), t, last ? 'new start' : 'backwards, at t');
  if (String([a.top, a.low]) !== String([b.top, b.low])) refuse('turns')('the pressure must stay');
  return [320, 174, 'Two pictures of one flow side by side. In the second one every arrow points the opposite way. The places of high and of low pressure are the same.', a.svg + b.svg,
    last ? 'Another example: waves that a wind carries to the right. The last picture of the film is on the left. With all arrows turned it is the start of the new flow.' : 'Another example: waves that a wind carries to the right. Every arrow is turned. The places of high and of low pressure stay where they are.'];
}
function same(_, lean) {
  need('same', lean, GIVEN, `PeriodicSolutionOn (Icc 0 T) 0 (fun x => -v x T) ${FILM}`); const end = 0.375, t = 0.125, at = [0.1, 0.2], f = balance(carried, carriedPressure, [...at, end - t]), back = (x, y, s) => carriedPressure(x, y, end - s), b = balance(backwards(carried, end), back, [...at, t]), rows = [['change', 'change'], ['+ carried', 'carried'], ['= pressure', 'push']];
  for (const e of [f, b]) if (Math.abs(e.change + e.carried - e.push) > 1e-5 || Math.abs(e.change) < 1 || Math.abs(e.push) < 1) refuse('same')('the terms must balance, and must not be 0');
  const v = [carried(...at, end - t)[1], backwards(carried, end)(...at, t)[1]], U = 6, part = (x0, e) => rows.map(([, k], i) => { const y = 64 + 34 * i, q = e[k]; return `<path class="line dash" d="M${x0} ${y - 6} V${y + 14}"/><rect class="in" x="${n1(Math.min(x0, x0 + U * q))}" y="${y - 4}" width="${n1(Math.abs(U * q))}" height="16"/>` + text(q > 0 ? x0 - 6 : x0 + 6, y + 9, n1(q), '', q > 0 ? 'end' : 'start'); }).join('');
  return [320, 160, `The terms of the equation at one place, forwards and backwards. The velocity is ${n1(v[0])} and ${n1(v[1])}. The three terms are ${and(rows.map(([, k]) => n1(f[k])))} in both.`, text(160, 14, 'forwards', 'num') + text(270, 14, 'backwards', 'num') + text(8, 40, 'velocity', '', 'start') + text(160, 40, n1(v[0]), 'num') + text(270, 40, n1(v[1]), 'num') + '<path class="off" d="M4 50 H316"/>' + rows.map(([s], i) => text(8, 73 + 34 * i, s, '', 'start')).join('') + part(160, f) + part(270, b),
    'The waves of the last cards, at one place and one moment. Only the second coordinate is shown. The velocity has turned. But the terms of the equation without friction are what they were.'];
}
function stirs(_, lean) {
  need('stirs', lean, GIVEN, FILM); const end = 2, X = (t) => 36 + 96 * t, Y = (v) => 128 - 100 * v, back = (t) => left(NU, end - t), real = (t) => left(NU, end) * left(NU, t), fades = (t) => left(NU, t), line = (f, cls) => `<path class="${cls}" d="${curve(f, 0, end, X, Y, 50)}"/>`;
  return [320, 156, `Three curves from the time 0 to ${end}. The flow falls from 1 to ${dec(fades(end), 2)}. Run backwards it rises from ${dec(back(0), 2)} to 1. A real flow from ${dec(real(0), 2)} falls to ${dec(real(end), 2)}.`, text(8, 14, 'strength', '', 'start') + lineTo([[X(0), Y(1) - 6], [X(0), Y(0)], [X(end) + 12, Y(0)]], 'line') + line(fades, 'line') + line(back, 'line thick') + line(real, 'line dash') + text(X(0) - 6, Y(1) + 5, '1', '', 'end') + text(X(0) - 6, Y(0) + 5, '0', '', 'end')
    + text(X(end) + 6, Y(1) + 5, 'backwards', 'num', 'start') + text(X(end) + 6, n1(Y(fades(end)) + 5), 'forwards', '', 'start') + text(X(end) + 6, n1(Y(real(end)) + 5), 'friction', '', 'start') + [0, 1, 2].map((t) => text(X(t), 146, t ? `t = ${t}` : '0')).join(''),
    `Sliding layers with friction, ν = ${NU}. Forwards they fade. Backwards they would stir themselves up, all alone. The dashed curve shows what friction really does to the same start.`];
}
export const film = {
  strips: { needs: ['show'], shows: ['given', 'both'], draw: strips }, turns: { needs: ['show'], shows: ['any', 'last'], draw: turns }, same: { needs: [], draw: same }, stirs: { needs: [], draw: stirs },
};
