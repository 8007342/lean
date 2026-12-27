// Pictures for the cards about a flow that is its own mirror picture (openspec/changes/human-proof-cards/design.md, section 4). The rules are
// those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption]. In all of them the direction k goes to the right.
import { dec, dot, lineTo, refuse, text, upTo } from './base.mjs';
import { arrow, need } from './spin.mjs';

const PI = Math.PI, S = (x) => Math.sin(2 * PI * x), C = (x) => Math.cos(2 * PI * x), tidy = (v) => (Math.abs(v) < 1e-9 ? 0 : v);
const START = '(hstart : ∀ x, u₀ (mirror k x) = mirror k (u₀ x))', STAYS = '∀ x, v (mirror k x) t = mirror k (v x t)', WALLS = '∀ x : Space n, x k = 0 ∨ x k = 1 / 2 → v x t k = 0', TIMES = '∀ t ∈ Icc 0 T,';
/** The mirror of lean/LeanBoard/Defs/Mirror.lean, for a list of coordinates. */
export const mirror = (k, x) => x.map((v, i) => (i === k ? tidy(-v) : v));
/** Four flows of lean/LeanBoard/Mirror: `taylorGreen`, `oneWay` and `crossVel` in Test.lean, and `cells` in Attack.lean. */
export const whirls = (nu) => ([x, y], t) => [S(x) * C(y), -C(x) * S(y)].map((v) => Math.exp(-8 * PI ** 2 * nu * t) * v);
export const along = (nu) => ([x], t) => [0, Math.exp(-4 * PI ** 2 * nu * t) * C(x)];
export const across = (nu) => ([, y], t) => [Math.exp(-4 * PI ** 2 * nu * t) * C(y), 0];
export const carried = (nu) => ([x, y], t) => { const [a, b] = whirls(nu)([x, y - t], t); return [a, b + 1]; };
/** Whether a flow is its own mirror picture in the direction k at the time t, on a grid of places. */
export const symmetric = (f, k, t = 0) => upTo(21).every((i) => upTo(21).every((j) => { const x = [i / 20 - 0.43, j / 20 - 0.21], a = f(mirror(k, x), t), b = mirror(k, f(x, t)); return Math.hypot(a[0] - b[0], a[1] - b[1]) < 1e-9; }));
/** The greatest speed across the plane x_k = c at the time t. */
export const through = (f, k, c, t = 0) => tidy(Math.max(...upTo(41).map((i) => Math.abs(f(k ? [i / 40, c] : [c, i / 40], t)[k]))));

/** A box of arrows: its corner, its width, the first x, the places, and the length of an arrow of speed 1. `bold` picks the strong ones. */
function box(f, t, { x0, y0, w, left, xs, ys, k, bold = () => false }) {
  const X = (x) => x0 + w * (x - left), Y = (y) => y0 + w * (1 - y);
  return { X, Y, svg: `<rect class="off" x="${x0}" y="${y0}" width="${w}" height="${w}"/>` + ys.flatMap((y) => xs.map((x) => { const [a, b] = f([x, y], t), s = Math.hypot(a, b); return s < 0.12 ? '' : arrow([X(x) - (k * a) / 2, Y(y) + (k * b) / 2], [X(x) + (k * a) / 2, Y(y) - (k * b) / 2], bold(x, y) ? 'line strong' : 'line'); })).join('') };
}
const odd = upTo(8).map((i) => (2 * i + 1) / 16), sides = odd.map((v) => v - 0.5), dashed = (x, y, w, cls = 'line dash') => lineTo([[x, y - 8], [x, y + w + 8]], cls);

function reflect(_, lean) {
  need('reflect', lean, 'if i = k then -x i else x i'); const O = 160, X = (x) => O + 88 * x, p = [1, 0.5], q = mirror(0, p), rows = [['towards the mirror', [-1, 0]], ['along the mirror', [0, 1]], ['both at once', [-1, 1]]], at = (i) => 128 + 58 * i;
  return [320, 276, `A mirror, drawn as a dashed line. The point (${p.join(', ')}) has the mirror picture (${q.map(String).join(', ').replace('-', '−')}). Below are three arrows and their mirror pictures.`,
    lineTo([[O, 20], [O, 266]], 'line dash') + text(O, 14, 'the mirror, xₖ = 0', 'num') + lineTo([[X(q[0]), 52], [X(p[0]), 52]], 'off') + dot(X(p[0]), 52) + dot(X(q[0]), 52) + text(X(p[0]), 40, 'x') + text(X(q[0]), 40, 'its picture') + text(X(p[0]), 74, `(${p.join(', ')})`, 'num') + text(X(q[0]), 74, `(${q.join(', ').replace('-', '−')})`, 'num')
    + rows.map(([s, v], i) => { const m = mirror(0, v), one = (x, [a, b], cls) => arrow([x - 16 * a, at(i) + 13 * b], [x + 16 * a, at(i) - 13 * b], cls); return text(312, at(i) - 22, s, '', 'end') + one(X(p[0]), v, 'line strong') + one(X(q[0]), m, 'line strong'); }).join(''),
    'On the right are a point and three arrows. On the left are their mirror pictures. Only the part of an arrow that points at the mirror is turned round.'];
}
function onedirection(_, lean) {
  need('onedirection', lean, '{n : ℕ} (k : Fin n)', START); const f = along(0), w = 132, tops = [0, 1].map((k) => through(f, k, 0));
  if (!symmetric(f, 0) || symmetric(f, 1) || tops[0] !== 0 || !(tops[1] > 0.9)) refuse('onedirection')('the flow must have the symmetry in the first direction only');
  const a = box(f, 0, { x0: 14, y0: 34, w, left: -0.5, xs: sides, ys: odd, k: 13 }), b = box(f, 0, { x0: 174, y0: 34, w, left: -0.5, xs: sides, ys: odd, k: 13 });
  return [320, 206, 'One flow, drawn twice. Its arrows go up in the middle and down at the sides. On the left an upright mirror stands in the middle, on the right a level mirror. The arrows run along the first and through the second.',
    a.svg + dashed(a.X(0), 34, w) + text(80, 16, 'this k: as in a mirror') + b.svg + lineTo([[166, b.Y(0.5)], [314, b.Y(0.5)]], 'line dash') + text(240, 16, 'the other: not') + text(80, 198, 'nothing across', 'num') + text(240, 198, 'flows across', 'num'),
    'The same flow twice, with a mirror in each of its two directions. It is its own mirror picture in the first direction only. So the claim speaks of the first mirror only.'];
}
const PAIR = [3 / 16, 13 / 16], isPair = (x, y) => Math.abs(x) === PAIR[0] && y === PAIR[1];
function ownpicture(_, lean) {
  need('ownpicture', lean, START); const f = carried(0), w = 208; if (!symmetric(f, 0)) refuse('ownpicture')('the start must be its own mirror picture');
  const a = box(f, 0, { x0: 56, y0: 28, w, left: -0.5, xs: sides, ys: odd, k: 15, bold: isPair }), [x, y] = PAIR;
  return [320, 266, 'Arrows in a box, with a dashed line in the middle. The left half is the mirror picture of the right half. One pair of arrows is marked: a place and its mirror picture.', a.svg + dashed(a.X(0), 28, w) + text(160, 14, 'xₖ = 0', 'num') + dot(a.X(x), a.Y(y), 3) + dot(a.X(-x), a.Y(y), 3) + text(56, 260, 'xₖ = −1/2') + text(264, 260, 'xₖ = 1/2'),
    'A start: whirls and a wind along the mirror. The two thick arrows sit at a place and at its mirror picture. Each arrow is the mirror picture of the other.'];
}
export const LATER = 1 / 4;
function staysso(_, lean) {
  need('staysso', lean, START, TIMES, STAYS); const f = carried(0), w = 136, one = (x0, t) => { const a = box(f, t, { x0, y0: 40, w, left: -0.5, xs: sides, ys: odd, k: 9, bold: isPair }); return a.svg + dashed(a.X(0), 40, w) + dot(a.X(PAIR[0]), a.Y(PAIR[1]), 2.5) + dot(a.X(-PAIR[0]), a.Y(PAIR[1]), 2.5) + text(x0 + w / 2, 20, t ? 't = 1/4' : 't = 0', 'num'); };
  if (![0, 0.1, LATER].every((t) => symmetric(f, 0, t)) || Math.abs(f(PAIR, 0)[0] - f(PAIR, LATER)[0]) < 0.2) refuse('staysso')('the pattern must change and keep the symmetry');
  return [320, 192, 'The same flow at two times, in two boxes with a dashed line in the middle. The pattern of the arrows has moved. At both times the left half is the mirror picture of the right half.', one(12, 0) + one(172, LATER),
    'A flow without friction at two times. A wind carries the whirls along the mirror, so the arrows at one place change. The thick arrows sit at the same two places in both boxes.'];
}
function twoplanes(_, lean) {
  need('twoplanes', lean, 'PeriodicSolutionOn (Icc 0 T) nu u₀ v p', STAYS, 'x k = 0 ∨ x k = 1 / 2'); const X = (x) => 160 + 190 * x, v = [0.7, 0.7], m = mirror(0, v), sum = v.map((a, i) => (a + m[i]) / 2), at = (i) => 92 + 62 * i, one = (x, i, [a, b]) => arrow([X(x) - 17 * a, at(i) + 17 * b], [X(x) + 17 * a, at(i) - 17 * b], 'line strong');
  if (sum[0] !== 0) refuse('twoplanes')('the parts across must cancel');
  const rows = [['the mirror', 'one is the picture', 'of the other', m, v], ['the period', 'both are', 'the same', v, v], ['so both', 'no part', 'across', sum, sum]];
  return [320, 254, 'A line with the places −1/2, 0 and 1/2. A mirror stands at 0. The mirror sends 1/2 to −1/2, and one period is just as long. Three rows show the arrows at −1/2 and at 1/2: by the mirror, by the period, and by both.',
    lineTo([[34, 40], [286, 40]], 'line') + lineTo([[X(0), 24], [X(0), 56]], 'line dash') + [[-0.5, '−1/2'], [0, '0'], [0.5, '1/2']].map(([x, s]) => (x ? dot(X(x), 40) : '') + text(X(x), x ? 26 : 16, s, 'num')).join('') + rows.map(([a, b, c, l, r], i) => one(-0.5, i, l) + one(0.5, i, r) + text(160, at(i) - 8, a, 'num') + text(160, at(i) + 9, b) + text(160, at(i) + 25, c)).join(''),
    'Why there is a wall at 1/2. The places 1/2 and −1/2 are mirror pictures, and they are one period apart. The slanted arrows are an example that cannot be right.'];
}
const EIGHTHS = upTo(7).map((i) => (i - 1) / 8), onWall = (x) => x === 0 || x === 0.5;
function slides(_, lean) {
  need('slides', lean, START, TIMES, WALLS); const f = whirls(0), w = 216; if ([0, 0.5].some((c) => through(f, 0, c) !== 0) || !(through(f, 0, 0.25) > 0.9)) refuse('slides')('nothing may flow through the walls');
  const a = box(f, 0, { x0: 52, y0: 34, w, left: -0.25, xs: EIGHTHS, ys: odd, k: 24, bold: onWall });
  return [320, 268, 'Whirls between two upright walls, at 0 and at 1/2. The arrows on the walls point along them, up or down. Between the walls some arrows go to the right and some to the left.', [0, 0.5].map((c) => dashed(a.X(c), 34, w, 'off')).join('') + a.svg + text(a.X(0), 16, 'xₖ = 0', 'num') + text(a.X(0.5), 16, 'xₖ = 1/2', 'num'),
    'Whirls between the walls. The thick arrows sit on the two walls. They are as long as the longest arrows between the walls: the wall does not brake the fluid.'];
}
function besides(_, lean) {
  need('besides', lean, START, TIMES, WALLS); const [f, g] = [whirls(0), across(0)], w = 136, xs = upTo(7).map((i) => (i - 1) / 8), speed = through(g, 0, 0);
  if (!symmetric(f, 0) || symmetric(g, 0) || through(f, 0, 0) !== 0 || !(speed > 0.9)) refuse('besides')('only the first flow may be its own mirror picture');
  const one = (x0, h) => { const a = box(h, 0, { x0, y0: 52, w, left: -0.25, xs, ys: odd, k: 14, bold: onWall }); return [0, 0.5].map((c) => dashed(a.X(c), 52, w, 'off')).join('') + a.svg + text(a.X(0), 38, '0') + text(a.X(0.5), 38, '1/2'); };
  return [320, 222, `Two flows with the same two planes, at 0 and at 1/2. On the left are whirls, and the arrows on the planes point along them. On the right are layers, and their arrows go straight through both planes.`,
    one(12, f) + one(172, g) + text(80, 16, 'start as in a mirror') + text(240, 16, 'start not so') + text(80, 214, 'speed across: 0', 'num') + text(240, 214, `up to ${dec(speed, 0)}`, 'num'),
    'On the left the start is its own mirror picture. On the right it is not, and the fluid streams across. Both flows solve the equations. The thick arrows sit on the two planes.'];
}
export const mirrors = Object.fromEntries(Object.entries({ reflect, onedirection, ownpicture, staysso, twoplanes, slides, besides }).map(([k, draw]) => [k, { needs: [], draw }]));
