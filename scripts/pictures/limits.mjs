// Pictures for the cards about the helicity of a flow and about friction that goes to 0 (openspec/changes/human-proof-cards/design.md,
// section 4). The rules are those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card
// stops the build. Each type gives [width, height, text alternative, drawing, caption].
import { and, curve, dec, dot, lineTo, refuse, text, upTo } from './base.mjs';
import { arrow, curl, need, place } from './spin.mjs';

const TAU = 2 * Math.PI, n1 = (v) => dec(v, 1);
const inner = (a, b) => a.reduce((s, v, i) => s + v * b[i], 0);
/** The mean of f over one box, at the middles of k parts. For a sum of a few sines this is the integral, up to rounding. */
const mean = (f, k = 24) => upTo(k).reduce((s, i) => s + f((i + 0.5) / k), 0) / k;

// ---- the helicity -------------------------------------------------------------------------------------
/** The corkscrew flow for side = 1 and its mirror image for side = -1: `twist` in lean/LeanBoard/Helicity/Test.lean. */
export const twist = (side) => (x) => [Math.sin(TAU * x[2]), side * Math.cos(TAU * x[2]), 0];
/** The integral of f · curl f over the box, for a flow that depends on the height only. */
export const helicity = (f) => mean((z) => { const x = [0.3, 0.6, z]; return inner(f(x), curl(f, x)); });
function corkscrew(p, lean) {
  need('corkscrew', lean, 'inner ℝ (v x t) (curl (v · t) x)', '{x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}');
  const all = [1, -1].map((side, i) => {
    const f = twist(side), total = helicity(f), x0 = 82 + i * 156, y0 = 178, at = (v, z) => { const [a, b] = place(v); return [x0 + 50 * a, y0 - 140 * z + 50 * b]; };
    if (Math.abs(total - side * TAU) > 1e-5) refuse('corkscrew')(`the total is ${total}, not ${side} times 2π`);
    const path = upTo(97).map((k) => k / 96);
    return { total, body: lineTo([at([0, 0, 0], 0), at([0, 0, 0], 1.1)], 'line dash') + lineTo(path.map((z) => at(f([0, 0, z]), z)), 'off') + upTo(17).map((k) => arrow(at([0, 0, 0], k / 16), at(f([0, 0, k / 16]), k / 16), k % 4 ? 'line' : 'line thick')).join('') + text(x0, 222, `total ${side < 0 ? '−' : ''}2π ≈ ${dec(total, 2)}`, 'num') + text(x0, 14, side < 0 ? 'its mirror image' : 'a corkscrew flow') };
  });
  return [320, 230, `Two flows that turn with the height, one the mirror image of the other. The totals over one box are ${dec(all[0].total, 2)} and ${dec(all[1].total, 2)}.`, all.map((a) => a.body).join(''),
    `Two flows, drawn along one line that goes up through the box. The arrows are the velocity. It has the same size everywhere, and its direction turns once from the bottom to the top. In the mirror image it turns the other way round. On the left the curl points along the velocity, on the right against it. So the left total is above 0 and the right one below 0.`];
}
/** How often two closed curves are linked: the integral of Gauss, from points on both. */
export function linking(a, b) {
  const step = (c, i) => c[(i + 1) % c.length].map((v, k) => v - c[i][k]), mid = (c, i) => c[(i + 1) % c.length].map((v, k) => (v + c[i][k]) / 2);
  let sum = 0;
  for (const i of a.keys()) for (const j of b.keys()) {
    const [p, q] = [step(a, i), step(b, j)], r = mid(a, i).map((v, k) => v - mid(b, j)[k]);
    sum += (r[0] * (p[1] * q[2] - p[2] * q[1]) + r[1] * (p[2] * q[0] - p[0] * q[2]) + r[2] * (p[0] * q[1] - p[1] * q[0])) / Math.hypot(...r) ** 3;
  }
  return sum / (4 * Math.PI);
}
/** Two rings of radius 1: one lies flat around the origin, the other stands upright `away` to the right. */
export const rings = (away, n = 160) => { const t = upTo(n).map((i) => (i * TAU) / n); return [t.map((s) => [Math.cos(s), Math.sin(s), 0]), t.map((s) => [0, away + Math.cos(s), Math.sin(s)])]; };
/** The steps [from, to] of a closed curve as a few long runs, so that a page need not hold hundreds of paths. */
function joined(steps) {
  const runs = [];
  for (const [p, q] of steps) if (runs.at(-1)?.at(-1) === p) runs.at(-1).push(q); else runs.push([p, q]);
  if (runs.length > 1 && runs.at(-1).at(-1) === runs[0][0]) runs[0] = [...runs.pop(), ...runs[0].slice(1)]; // over the place where the list begins
  else if (runs.length === 1 && runs[0].at(-1) === runs[0][0]) runs[0].push(runs[0][1]); // no seam in a whole ring
  return runs;
}
function links() {
  const all = [[1, 56, 'linked'], [2.5, 184, 'not linked']].map(([away, x0, name]) => {
    const two = rings(away), count = Math.abs(linking(...two)), whole = Math.round(count), at = (x) => { const [a, b] = place(x); return [x0 + 34 * a, 66 + 34 * b]; };
    if (Math.abs(count - whole) > 0.01) refuse('links')(`the rings are linked ${count} times, and that is no whole number`);
    // A ring has a gap where the other one passes in front of it. The first axis comes towards the reader.
    const seen = two.map((c) => c.map((x) => [x, at(x)])), hidden = ([x, [u, v]], other) => seen[other].some(([y, [r, s]]) => y[0] > x[0] + 1e-6 && Math.hypot(u - r, v - s) < 5);
    const body = seen.map((c, i) => joined(c.map((x, k) => [x, c[(k + 1) % c.length]]).filter(([x, y]) => !hidden(x, 1 - i) && !hidden(y, 1 - i)).map(([x, y]) => [x[1], y[1]])).map((run) => lineTo(run, 'line strong')).join('')).join('');
    return { whole, body: body + text(x0 + 17 * away, 128, name) + text(x0 + 17 * away, 148, `number ${whole}`, 'num') };
  });
  return [320, 156, `Two pairs of rings. The first two are linked, with the number ${all[0].whole}. The other two are not, with the number ${all[1].whole}.`, all.map((a) => a.body).join(''),
    `This is a picture of an idea, not of a flow in this theorem. Think of a fluid that spins only inside two thin rings. Then two things give the helicity: how strong the spin is, and how often the rings are linked. The number under each pair is computed from the two curves, without its sign.`];
}

// ---- friction that goes to 0 --------------------------------------------------------------------------
/** The speed of the sliding layers at the height y and the time t: `layers` in lean/LeanBoard/Inviscid/Test.lean. */
export const speed = (nu, t) => (y) => Math.exp(-4 * Math.PI ** 2 * nu * t) * Math.sin(TAU * y);
/** The two distances between the layers with the viscosity nu and without friction: the total of the squares, and the largest. */
export const APART = {
  square: (nu, t) => mean((y) => (speed(nu, t)(y) - speed(0, t)(y)) ** 2),
  largest: (nu, t) => Math.max(...upTo(24).map((i) => Math.abs(speed(nu, t)(i / 24) - speed(0, t)(i / 24)))),
};
// What the Lean of the card must say, a C that is large enough for the layers up to the time 1, one that is too small, and the bound.
const SAYS = {
  square: { lean: ['‖v x t - v₀ x t‖ ^ 2', '≤ C * nu ^ 2', '∃ C : ℝ, ∀ nu ≥ 0'], word: 'total of the squares', big: 780, small: 200, of: (nu) => nu ** 2, sign: 'ν²', low: 'C · ν²' },
  largest: { lean: ['∀ x, ‖v x t - v₀ x t‖ ≤ C * √nu', '∃ C : ℝ, ∀ nu ≥ 0'], word: 'largest difference', big: 4.1, small: 2, of: Math.sqrt, sign: '√ν', low: 'C · √ν' },
};
function layers({ show }, lean) {
  need('layers', lean, SAYS[show].lean[0]);
  const nu = 0.01, t = 1, first = speed(0, t), second = speed(nu, t), parts = [['no friction', first], [`ν = ${nu}`, second], ['difference', (y) => first(y) - second(y)]], ys = upTo(17).map((i) => i / 16), Y = (y) => 146 - 116 * y;
  const body = parts.map(([name, f], i) => {
    const X = (v) => 54 + i * 106 + 42 * v;
    return text(X(0), 14, name) + lineTo([[X(0), Y(0)], [X(0), Y(1)]], 'line dash') + `<path class="off" d="${upTo(65).map((k) => `${k ? 'L' : 'M'}${n1(X(f(k / 64)))} ${n1(Y(k / 64))}`).join(' ')}"/>` + ys.filter((y) => Math.abs(f(y)) > 0.02).map((y) => arrow([X(0), Y(y)], [X(f(y)), Y(y)], i === 2 ? 'line thick' : 'line')).join('');
  }).join('');
  const value = APART[show](nu, t), square = show === 'square';
  return [320, 176, `The speed of layers that slide, at 17 heights: without friction, with the viscosity ${nu}, and the difference of the two. The ${SAYS[show].word} is about ${dec(value)}.`, body + text(160, 168, `${SAYS[show].word}: ${dec(value)}`, 'num'),
    `An example: layers that slide over each other, at the time 1. Both flows had the same start. With friction the layers have become slower. The arrows on the right are the differences. ${square ? 'We square the length of each one and take the integral over one box' : 'We take the longest one of all'}. The number is rounded.`];
}
const NUS = [0.02, 0.01, 0.005];
function apart({ show }, lean) {
  const s = SAYS[show]; need('apart', lean, ...s.lean);
  const top = APART[show](NUS[0], 1), X = (t) => 34 + 206 * t, Y = (v) => 126 - (100 * v) / top, d = show === 'square' ? 4 : 3;
  if (NUS.some((nu) => upTo(41).some((i) => APART[show](nu, i / 40) > s.big * s.of(nu) + 1e-12))) refuse('apart')(`C = ${s.big} is too small`);
  const body = text(8, 14, s.word, '', 'start') + lineTo([[X(0), 22], [X(0), Y(0)], [X(1) + 12, Y(0)]], 'line') + NUS.map((nu) => `<path class="line strong" d="${curve((t) => APART[show](nu, t), 0, 1, X, Y, 40)}"/>` + text(X(1) + 8, n1(Y(APART[show](nu, 1)) + 1), `ν = ${nu}`, '', 'start')).join('') + text(X(0), 143, '0') + text(X(1), 143, 't = 1')
    + text(66, 170, 'viscosity', 'num') + text(158, 170, 'at t = 1', 'num') + text(256, 170, s.low, 'num') + NUS.map((nu, i) => text(66, 190 + 18 * i, String(nu)) + text(158, 190 + 18 * i, dec(APART[show](nu, 1), d)) + text(256, 190 + 18 * i, dec(s.big * s.of(nu), d))).join('');
  return [320, 236, `Three curves over the time from 0 to 1, for the viscosities ${and(NUS.map(String))}. They start at 0 and rise. At the time 1 they are at ${and(NUS.map((nu) => dec(APART[show](nu, 1), d)))}.`, body,
    `An example: layers that slide over each other, up to the time T = 1. Each curve compares the flow with one viscosity and the flow without friction. The last column takes C = ${s.big} in every row. This C is large enough for these layers up to the time 1. The numbers are rounded.`];
}
function rate({ show }, lean) {
  const s = SAYS[show]; need('rate', lean, ...s.lean);
  const square = show === 'square', end = square ? 0.02 : 0.1, at = upTo(9).map((i) => (end * i) / 8), high = s.big * s.of(end), X = (nu) => 38 + (212 * nu) / end, Y = (v) => 140 - (116 * v) / high, lines = [s.big, s.small];
  if (at.some((nu) => APART[show](nu, 1) > s.big * s.of(nu) + 1e-12)) refuse('rate')('a dot lies above the upper curve');
  if (!at.some((nu) => APART[show](nu, 1) > s.small * s.of(nu))) refuse('rate')('no dot lies above the lower curve');
  // Both curves begin at 0. The root is steep there, so the points of the curve are close together near 0.
  const path = (C) => upTo(81).map((i) => end * (i / 80) ** 2).map((nu, i) => `${i ? 'L' : 'M'}${n1(X(nu))} ${n1(Y(C * s.of(nu)))}`).join(' ');
  const body = text(8, 14, `${s.word} at t = 1`, '', 'start') + lineTo([[X(0), 24], [X(0), Y(0)], [X(end) + 14, Y(0)]], 'line') + lines.map((C, i) => `<path class="line ${i ? 'dash' : 'strong'}" d="${path(C)}"/>` + text(X(end) + 6, n1(Y(C * s.of(end)) + 5), `${C} · ${s.sign}`, i ? '' : 'num', 'start')).join('') + at.map((nu) => dot(X(nu), Y(APART[show](nu, 1)), 3.5)).join('') + text(X(0), 158, '0') + text(X(end), 158, `ν = ${end}`);
  const half = end / 2, f = (nu) => dec(s.of(nu), square ? 4 : 3);
  return [320, 166, `Nine dots for nine viscosities from 0 to ${end}, and two curves C · ${s.sign}. With C = ${s.big} no dot lies above the curve. With C = ${s.small} some do.`, body,
    `An example: layers that slide over each other. Each dot is one viscosity. For the bound, one C must serve for all of them. Here C = ${s.small} is too small, and C = ${s.big} is large enough. For ν = ${end} the number ${s.sign} is ${square ? '' : 'about '}${f(end)}. For ν = ${half} it is ${square ? '' : 'about '}${f(half)}.`];
}

export const limits = {
  corkscrew: { needs: [], draw: corkscrew }, links: { needs: [], about: () => ['theorem helicity_conserved'], draw: links },
  layers: { needs: ['show'], shows: Object.keys(SAYS), draw: layers }, apart: { needs: ['show'], shows: Object.keys(SAYS), draw: apart }, rate: { needs: ['show'], shows: Object.keys(SAYS), draw: rate },
};
