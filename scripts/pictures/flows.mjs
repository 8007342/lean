// Pictures for the cards about flows and about functions of time (openspec/changes/human-proof-cards/design.md, section 4). The rules are
// those of ../human-pictures.mjs, which draws what comes back from here: every number is computed, or read from the Lean of the card, and
// a picture that is not about that Lean stops the build. Each type gives [width, height, text alternative, drawing, caption].
import { esc } from '../site-lib.mjs';
import { and as list, upTo } from './base.mjs';
import { largest } from './geometry.mjs';

const text = (x, y, s, cls = '', anchor = 'middle') => `<text x="${r1(x)}" y="${r1(y)}" text-anchor="${anchor}"${cls ? ` class="${cls}"` : ''}>${esc(s)}</text>`;
const r1 = (v) => String(Number(Number(v).toFixed(1)));
const num = (v, d = 2) => String(Number(v.toFixed(d))).replace(/^-0$/, '0').replace('-', '−');
const path = (d, cls = 'line') => `<path class="${cls}" d="${d}"/>`;
const full = (x, y, r = 5) => `<g class="dot"><circle cx="${r1(x)}" cy="${r1(y)}" r="${r}"/></g>`, empty = (x, y, r = 5) => `<circle class="out" cx="${r1(x)}" cy="${r1(y)}" r="${r}"/>`;
const squash = (s) => s.replace(/\s+/g, ' ');
const need = (type, lean, ...parts) => { for (const s of parts) if (!squash(lean).includes(s)) throw new Error(`the picture “${type}”: “${s}” is not in this Lean`); };
const pick = (type, field, all, name) => { if (!Object.hasOwn(all, name)) throw new Error(`the picture “${type}”: "${field}" is ${name}, not one of ${Object.keys(all).join(', ')}`); return all[name]; };
function arrow(x, y, dx, dy, cls = 'line') {
  const n = Math.hypot(dx, dy), h = Math.min(5, n * 0.45), a = Math.atan2(dy, dx), side = (s) => `${r1(x + dx - h * Math.cos(a + s))} ${r1(y + dy - h * Math.sin(a + s))}`;
  return n < 0.8 ? '' : path(`M${r1(x)} ${r1(y)} L${r1(x + dx)} ${r1(y + dy)} M${side(0.5)} L${r1(x + dx)} ${r1(y + dy)} L${side(-0.5)}`, cls);
}

// ---- flows in the plane --------------------------------------------------------------------------------
const S = (a) => Math.sin(2 * Math.PI * a), C = (a) => Math.cos(2 * Math.PI * a);
const bump = (r) => (Math.abs(r) < 1 ? (1 - r * r) ** 2 : 0);
export const FLOWS = {
  rest: () => [0, 0],
  constant: () => [1, 0.5],
  spread: (x, y) => [x, y],
  turn: (x, y) => [-y, x],
  faster: (x, y, t) => [t, t / 2],
  eddy: (x, y) => { const b = bump(Math.hypot(x, y)); return [-y * b, x * b]; }, // a turn that is 0 outside the unit disc
  waves: (x, y) => [S(y), S(x)], // period 1; with the pressure below it solves the equations without friction, and with it both only fade
  wind: () => [3, 0],
  shear: (x, y) => [2 * y, 0], // slow where it is drawn, but its speed changes from place to place
  along: (x, y) => [x * y, 0], // the field v of the card “The transport term”
};
export const wavePressure = (x, y) => C(x) * C(y), waveSpin = (x, y) => 2 * Math.PI * (C(x) - C(y));
const slope = (f, i, j, x, y, h = 1e-4) => (j ? f(x, y + h)[i] - f(x, y - h)[i] : f(x + h, y)[i] - f(x - h, y)[i]) / (2 * h);
/** The divergence and the vorticity of a flow at a point, from its values. */
export const divergence = (f, x, y) => slope(f, 0, 0, x, y) + slope(f, 1, 1, x, y), vorticity = (f, x, y) => slope(f, 1, 0, x, y) - slope(f, 0, 1, x, y);
/** The size of the derivative at a point: the largest stretch of a unit vector. */
export const steep = (f, x, y) => largest([0, 1].map((i) => [0, 1].map((j) => slope(f, i, j, x, y)))).norm;
/** The least and the largest speed in the box [−half, half]². */
export const speeds = (f, half, n = 40) => { const all = upTo(n + 1).flatMap((i) => upTo(n + 1).map((j) => Math.hypot(...f(half * ((2 * i) / n - 1), half * ((2 * j) / n - 1))))); return [Math.min(...all), Math.max(...all)]; };
/** The energy of ℓ u(ℓx) in dimension n, if that of u is 1: the square of the first ℓ, and one 1/ℓ for each direction. */
export const zoomed = (l, n) => l ** 2 * (1 / l) ** n;

// One flow in a square box: its arrows at m × m points of [-1,1]², and a dot where the speed is 0.
function box(f, x0, y0, w, { m = 5, scale, half = 1, cls = 'line' }) {
  let out = `<rect class="off" x="${r1(x0)}" y="${r1(y0)}" width="${r1(w)}" height="${r1(w)}"/>`;
  for (const i of upTo(m)) for (const j of upTo(m)) {
    const x = half * ((2 * i + 1) / m - 1), y = half * (1 - (2 * j + 1) / m), px = x0 + ((x / half + 1) / 2) * w, py = y0 + ((1 - y / half) / 2) * w, [a, b] = f(x, y).map((v) => v * scale);
    out += Math.hypot(a, b) < 0.8 ? full(px, py, 1.5) : arrow(px - a / 2, py + b / 2, a, -b, cls);
  }
  return out;
}
// Boxes side by side, three in a row, each [flow, scale, first line, second line, m].
function boxes(all, half = 1) {
  const per = Math.min(3, all.length), w = per === 1 ? 170 : per === 2 ? 146 : 98, gap = 11, left = (320 - per * w - (per - 1) * gap) / 2, tall = w + 44;
  const body = all.map(([f, scale, a, b, m = per === 3 ? 4 : 5], i) => { const row = Math.floor(i / per), n = Math.min(per, all.length - row * per), x = left + (i % per) * (w + gap) + ((per - n) * (w + gap)) / 2, y = 4 + row * tall; return box(f, x, y, w, { m, scale, half }) + text(x + w / 2, y + w + 16, a, 'num') + text(x + w / 2, y + w + 32, b); }).join('');
  return [320, Math.ceil(all.length / per) * tall, body];
}
const at = (f, t) => (x, y) => f(x, y, t), HALF = 0.5; // the part of the plane in the picture “steep”: side 1
const DRAWN = {
  rest(lean) {
    need('flow', lean, 'nu 0 0 0 0');
    return [[[FLOWS.rest, 1, 'v = 0', 'at every time']], 'A fluid at rest: the velocity is 0 at every point.', 'Each dot is a point where the fluid does not move. The picture is the same at every time. It shows the plane, and the test is for every dimension.'];
  },
  constant(lean) {
    need('flow', lean, '(fun _ _ => c) (fun _ _ => 0)');
    return [[[FLOWS.constant, 24, 'at time 0', 'v = c'], [FLOWS.constant, 24, 'later', 'v = c']], 'The same arrow at every point, at time 0 and later.', 'Every arrow is the same vector c, at each place and at each time. Nothing changes, so no force and no change of pressure is needed.'];
  },
  spread(lean) {
    need('flow', lean, '(fun x => x)');
    const d = divergence(FLOWS.spread, 0.3, 0.2);
    return [[[FLOWS.spread, 22, 'v(x) = x', `divergence ${num(d)} in the plane`]], `The arrows point away from the middle. The divergence is ${num(d)} in the plane.`, `The fluid spreads out from every point. In the plane that gives divergence ${num(d)}, one for each direction. In the space of the test it is ${num(d + 1)}. A solution must have 0.`];
  },
  speedup(lean) {
    need('flow', lean, '(fun _ t => t • c)', '-inner ℝ c x');
    return [[0, 1, 2].map((t) => [at(FLOWS.faster, t), 13, `t = ${t}`, t ? `v = ${t === 1 ? '' : t}c` : 'at rest', 3]), 'At time 0 the fluid is at rest. At time 1 every arrow is c, and at time 2 it is 2c.', 'All of the fluid moves in the direction c, and faster and faster. The pressure falls in that direction everywhere, and this pushes the fluid.'];
  },
  turn(lean) {
    need('flow', lean, '(EuclideanSpace.single 0 1) 1 - fderiv ℝ v x (EuclideanSpace.single 1 1) 0');
    const f = FLOWS.turn, a = slope(f, 1, 0, 0.3, 0.2), b = slope(f, 0, 1, 0.3, 0.2);
    return [[[f, 22, 'v(x) = (−x₂, x₁)', `${num(a)} − (${num(b)}) = ${num(vorticity(f, 0.3, 0.2))}`]], `A turn against the clock. Its vorticity is ${num(a)} minus ${num(b)}, which is ${num(a - b)}.`, `To the right the arrows point more and more up: ∂₁v₂ = ${num(a)}. Upwards they point more and more to the left: ∂₂v₁ = ${num(b)}. So ω = ${num(a)} − (${num(b)}) = ${num(a - b)}. A turn with the clock gives ${num(b - a)}.`];
  },
  squeeze(lean) {
    need('flow', lean, 'divergence u₀ x = 0');
    const [a, b] = [FLOWS.turn, FLOWS.spread], [p, q] = [a, b].map((f) => num(divergence(f, 0.3, 0.2)));
    return [[[a, 20, 'allowed', `divergence ${p}`], [b, 20, 'not allowed', `divergence ${q}`]], `Two smooth flows in the plane: a turn with divergence ${p}, which is allowed, and one that spreads out with divergence ${q}, which is not.`, `Both flows are smooth. The left one only turns: as much flows into each small region as out of it. In the right one more flows out than in, so it fails the first condition.`];
  },
  steep(lean) {
    need('flow', lean, '‖fderiv ℝ u₀ x‖ ^ 2');
    const all = [FLOWS.wind, FLOWS.shear].map((f) => { const v = [[0.1, 0.2], [-0.4, 0.3], [0, 0]].map(([x, y]) => steep(f, x, y)), [a, b] = speeds(f, HALF); if (Math.max(...v) - Math.min(...v) > 1e-6) throw new Error('the picture “flow”: the size of the derivative is not the same everywhere, so one number does not say it'); return { size: num(v[0]), square: num(v[0] ** 2), speed: num(b - a) === '0' ? num(a) : `${num(a)} to ${num(b)}` }; });
    return [[[FLOWS.wind, 7, `speed ${all[0].speed}`, `size of derivative ${all[0].size}`], [FLOWS.shear, 7, `speed ${all[1].speed}`, `size of derivative ${all[1].size}`]], `Two flows in a square of side 1. Left: speed ${all[0].speed}, derivative of size ${all[0].size}. Right: speed ${all[1].speed}, derivative of size ${all[1].size}.`,
      `Two flows in the plane, with arrows to the same scale. On the left all arrows are equal. On the right they are short, and change from row to row. The squares of the two sizes are ${all[0].square} and ${all[1].square}.`, HALF];
  },
  zoom(lean) {
    need('flow', lean, 'l • u (l ^ 2 * t) (l • x)');
    const l = 2, f = FLOWS.eddy, g = (x, y) => f(l * x, l * y).map((v) => l * v);
    return [[[f, 46, 'old flow', `time ${l * l}t`, 7], [g, 46, 'new flow', 'time t', 7]], `An eddy, and for ℓ = ${l} the same eddy half as wide with arrows ${l} times as long.`, `An example with ℓ = ${l}. The new flow has the same shape, ${l} times smaller. Its fastest arrows are ${l} times as long. It shows at time t what the old flow shows at time ${l * l}t.`];
  },
  five(lean) {
    need('flow', lean, 'nu 0 0 0 0', '(fun _ _ => c) (fun _ _ => 0)', '(fun x => x)', '-inner ℝ c x', '(fun _ t => t • c) p');
    const go = at(FLOWS.faster, 1);
    return [[[FLOWS.rest, 1, '1: rest', 'a solution'], [FLOWS.constant, 18, '2: constant', 'a solution'], [FLOWS.spread, 17, '3: v = x at 0', 'no solution'], [go, 18, '4: faster', 'a solution'], [go, 18, '5: faster', 'no solution']], 'Five flows: rest, a constant flow, one that spreads out, and twice a flow that becomes faster. Tests 3 and 5 say “no solution”.', 'The five flows of the five tests. Tests 4 and 5 have the same flow. In test 4 the pressure may be any smooth one, and in test 5 it must repeat.'];
  },
};
function flow({ f }, lean) {
  const [all, label, caption, half] = pick('flow', 'f', DRAWN, f)(lean), [w, h, body] = boxes(all, half);
  return [w, h, label, body, caption];
}
// The derivative of v along u: two points, one step of the way of u apart.
function step(p, lean) {
  need('step', lean, 'fderiv ℝ v x (u x)', 'inner ℝ');
  const h = 0.5, [x, y] = [1, 1], f = FLOWS.along, a = f(x, y)[0], b = f(x + h, y)[0], k = 70, X = (v) => 20 + v * 90, Y = 50;
  const body = path(`M${X(x - 1)} ${Y + 44} H310`, 'line dash') + arrow(34, Y + 24, 40, 0) + text(28, Y + 29, 'u', 'num', 'end') + [[x, a, 'at x'], [x + h, b, 'a step on']].map(([q, v, s], i) => { const px = X(1) + i * 90, py = Y + 44; return full(px, py) + arrow(px, py - 24 - i * 34, v * k * 0.9, 0, 'line strong') + path(`M${px} ${py - 6} V${py - 24 - i * 34}`, 'line dash') + text(px + v * k * 0.45, py - 32 - i * 34, `v = (${num(v)}, 0)`, 'num') + text(px, py + 22, s); }).join('');
  return [320, 122, `The field v at a point and half a step further in the direction u: it grows from ${num(a)} to ${num(b)}.`, body,
    `Here v(x) = (x₁x₂, 0) and u = (1, 0). We go from x = (1, 1) half a step in the direction u, and v grows from ${num(a)} to ${num(b)}. For a whole step that is ${num((b - a) / h)}, so (u·∇)v = (${num((b - a) / h)}, 0) = (x₂, 0). The field u does not change here, so (v·∇)u is 0.`];
}

// ---- tiles ---------------------------------------------------------------------------------------------
const TILE = {
  value: { need: ['EuclideanSpace.single i 1'], label: 'Six tiles with the same pattern of arrows. The arrow at x is the same one tile to the right and one tile up.' },
  start: { need: [/IsOnePeriodic u₀|InitialVelocityConditionPeriodic u₀/], label: 'Six tiles with the same pattern of arrows.' },
  solution: { need: ['IsOnePeriodic (v · t)', 'IsOnePeriodic (p · t)'], label: 'Two rows of three tiles. Above, the arrows of the velocity repeat. Below, the dots of the pressure repeat.' },
  flow: { need: [/ExistenceAndSmoothnessPeriodic \S+ \S+ \S+ v p|PeriodicSolutionOn \([^()]+\) \S+ \S+ v p/], label: 'Two rows of three tiles. Above, the arrows of the velocity repeat. Below, the dots of the pressure repeat.' },
  spin: { need: ['Set.Ico (0 : ℝ) 1', 'vorticity (v · t) x ^ 2'], label: 'Six tiles with the same pattern of squares. One tile is marked: its left and lower edges are in, the other two are not.' },
};
function tiles({ show }, lean) {
  const T = pick('tiles', 'show', TILE, show), w = 100, x0 = 10, y0 = 6, both = show === 'solution' || show === 'flow', gap = both ? 26 : 0;
  for (const s of T.need) if (s instanceof RegExp ? !s.test(squash(lean)) : !squash(lean).includes(s)) throw new Error(`the picture “tiles”: “${s.source ?? s}” is not in this Lean`);
  const m = 5, X = (x) => x0 + x * w, Y = (y) => y0 + (2 - y) * w + (y < 1 ? gap : 0), spinTop = 16 * Math.PI ** 2;
  let out = '';
  for (const i of upTo(3)) for (const j of upTo(2)) out += `<rect class="off" x="${X(i)}" y="${Y(j + 1) + (j ? 0 : gap)}" width="${w}" height="${w}"/>`;
  for (const i of upTo(3 * m)) for (const j of upTo(2 * m)) {
    const x = (i + 0.5) / m, y = (j + 0.5) / m, px = X(x), py = Y(y);
    if (show === 'spin') { const s = (waveSpin(x, y) ** 2 / spinTop) * 15; out += s < 0.6 ? full(px, py, 1) : `<rect class="in" x="${r1(px - s / 2)}" y="${r1(py - s / 2)}" width="${r1(s)}" height="${r1(s)}"/>`; } else if (both && y < 1) { const p = wavePressure(x, y), r = r1(1 + 6 * Math.abs(p)); out += p > 0 ? full(px, py, r) : `<circle class="in" cx="${r1(px)}" cy="${r1(py)}" r="${r}"/>`; } else { const [a, b] = FLOWS.waves(x, y).map((v) => v * 13); out += Math.hypot(a, b) < 0.8 ? full(px, py, 1) : arrow(px - a / 2, py + b / 2, a, -b); }
  }
  if (show === 'value') { const [x, y] = [0.3, 0.3], [a, b] = FLOWS.waves(x, y).map((v) => v * 24); for (const [i, j] of [[0, 0], [1, 0], [0, 1]]) out += `<circle class="hit" cx="${X(x + i)}" cy="${Y(y + j)}" r="16"/>${arrow(X(x + i) - a / 2, Y(y + j) + b / 2, a, -b, 'line strong')}`; out += [['x', 0, 0], ['x + e₁', 1, 0], ['x + e₂', 0, 1]].map(([s, i, j]) => `<rect class="hit" x="${X(x + i) + 16}" y="${Y(y + j) - 11}" width="${s.length * 8 + 6}" height="20" rx="4"/>${text(X(x + i) + 20, Y(y + j) + 4, s, 'num', 'start')}`).join(''); }
  if (show === 'spin') out += path(`M${X(1)} ${Y(1)} V${Y(0)} H${X(2)}`, 'line strong') + path(`M${X(1)} ${Y(1)} H${X(2)} V${Y(0)}`, 'line dash') + text(X(1), Y(0) + 17, '0') + text(X(2), Y(0) + 17, '1');
  if (both) out += text(160, y0 + w + 17, 'the velocity', 'num') + text(160, y0 + 2 * w + gap + 17, 'the pressure', 'num');
  const set = timesIn(show === 'flow' ? squash(lean).match(/PeriodicSolutionOn \([^()]+\) \S+ \S+ v p/)?.[0] ?? '' : lean), when = !both || !set ? '' : set.J ? ' in J' : ` t with 0 ≤ t ${set.last ? '≤' : '<'} ${set.to}`;
  const caption = { value: 'An example in the plane with period 1. One step to the next tile, to the right or up, leads to the same arrow. On a card about any kind of value, the arrow stands for f(x).',
    start: 'An example in the plane: every tile has side 1 and shows the same arrows. The arrows go on like this without end, so they do not become short far away.' + (/IsOnePeriodic u₀/.test(lean) ? '' : ` This flow is smooth, and its divergence is ${num(divergence(FLOWS.waves, 0.3, 0.2))}. The card is about such flows in space.`),
    solution: `An example at one time${when}, in the plane. Every tile has side 1. Full dots are high pressure, and the others are low. Both patterns must repeat, the arrows and the dots.`,
    flow: `An example at one time${when}, in the plane. Every tile has side 1. Full dots are high pressure, and the others are low. Both patterns repeat, the arrows and the dots.`,
    spin: `An example at one time. The size of a square shows ω² at that point. Only the marked tile is added up. Its thick edges, where a coordinate is 0, are in. Its dashed edges, where one is 1, are out.` }[show];
  return [320, 2 * w + y0 + (both ? gap + 26 : show === 'spin' ? 24 : 6), T.label, out, caption];
}

// ---- the equation, term by term -----------------------------------------------------------------------
const WHAT = [['change', 'in time'], ['change along', 'the flow'], ['friction', ''], ['push of the', 'pressure'], ['outside', 'force']];
/** The power of ℓ that each term of the equation gets, from the powers in `l • u (l ^ 2 * t) (l • x)` and `l ^ 2 * p …`. */
export function powers(lean) {
  const s = squash(lean), m = s.match(/fun t x => l • u \(l \^ (\d+) \* t\) \(l • x\)/), q = s.match(/fun t x => l \^ (\d+) \* p \(l \^ (\d+) \* t\) \(l • x\)/);
  if (!m || !q || m[1] !== q[2]) throw new Error('the picture “terms”: the zoomed velocity and pressure are not in this Lean');
  const time = Number(m[1]); // the velocity has one ℓ in front, and each derivative in the place gives one more
  return [1 + time, 1 + 1 + 1, 1 + 1 + 1, Number(q[1]) + 1];
}
function terms({ show }, lean) {
  const s = squash(lean), v = /fderiv ℝ \(v · t\)|\bv p\b/.test(s) ? 'v' : 'u', signs = ['', '+', '=', '−', '+'];
  const names = [`∂ₜ${v}`, `(${v}·∇)${v}`, `ν∆${v}`, '∇p', 'f'], hit = { left: [0, 1], right: [2, 3, 4], force: [4], scale: [0, 1, 2, 3] };
  const on = pick('terms', 'show', hit, show);
  if (show === 'left' && !/(\)| J) t \+ fderiv ℝ \(/.test(s)) need('terms', lean, ') t + fderiv ℝ (');
  if (show === 'right') need('terms', lean, `• Δ (${s.includes('(u t) x') ? 'u t' : 'v · t'}) x - gradient (`);
  const force = show === 'force' ? /Periodic nu u₀ 0 v p/.test(s) || need('terms', lean, 'nu u₀ 0 v p') : / \+ f x t/.test(s), five = force || show === 'force', p = show === 'scale' ? powers(lean) : null;
  if (p && new Set(p).size !== 1) throw new Error(`the picture “terms”: the terms get different powers of ℓ, ${p.join(', ')}`);
  const cells = [[0, 28, 76], [1, 132, 92], [2, 28, 76], [3, 132, 76], ...(five ? [[4, 236, 70]] : [])], h = 62, y = (i) => (i < 2 ? 4 : 4 + h + 12);
  const body = cells.map(([i, x, w]) => { const gone = show === 'force' && i === 4, under = p ? [`× ℓ${'⁰¹²³⁴⁵'[p[i]]}`, ''] : gone ? ['no outside', 'force'] : WHAT[i];
    return (signs[i] ? text(x - 14, y(i) + 28, signs[i], 'big') : '') + `<rect class="${gone ? 'out' : on.includes(i) ? 'hit' : 'off'}" x="${x}" y="${y(i)}" width="${w}" height="${h}" rx="6"/>` + text(x + w / 2, y(i) + 23, gone ? '0' : names[i], 'num') + text(x + w / 2, y(i) + 41, under[0]) + (under[1] ? text(x + w / 2, y(i) + 55, under[1]) : ''); }).join('');
  const label = `The equation: ${v === 'v' ? 'v' : 'u'} changes in time, plus along the flow, equals friction minus the gradient of the pressure${five ? ` plus ${show === 'force' ? 'the force 0' : 'the force'}` : ''}.`;
  const caption = { left: `The marked boxes are the left side. The first is how ${v} changes at a fixed place. The second is the change that comes from moving on with the flow, to a place where ${v} is different.`,
    right: `The marked boxes are the right side, with the signs in front of them. ${force ? 'The force f is given from outside.' : 'There is no box for an outside force.'} The minus sign says that the fluid is pushed from high pressure to low.`,
    force: 'The dashed box is the outside force, and here it is 0. The other four boxes stay as they are.', scale: `Each box gets the factor ℓ${'⁰¹²³⁴⁵'[p?.[0]]}, so the equation stays true. For ℓ = 2 that is ${2 ** (p?.[0] ?? 0)} times. In the first box one ℓ is from the front and ℓ² from the time. In the last, ℓ² is from the front and one ℓ from ∇.` }[show];
  return [320, 2 * h + 20, label, body, caption];
}

// ---- the table of derivatives -------------------------------------------------------------------------
function matrix({ a }, lean) {
  const trace = /\.trace/.test(lean); need('matrix', lean, 'fderiv ℝ v x', trace ? '.trace ℝ (Space n)' : '(EuclideanSpace.single i 1) i');
  const n = a?.length; if (!(n === 2 || n === 3) || a.some((r) => r.length !== n || r.some((v) => !Number.isInteger(v)))) throw new Error('the picture “matrix”: "a" must be 2 or 3 rows of as many whole numbers');
  if (a.every((r, i) => r.every((v, j) => i === j || !v))) throw new Error('the picture “matrix”: take a number other than 0 off the diagonal, else nobody sees that it does not count');
  const w = 62, h = 34, x0 = 70, y0 = 24, sub = '₁₂₃', sum = a.reduce((s, r, i) => s + r[i], 0), diagonal = a.map((r, i) => r[i]).map((v, i) => (v < 0 ? (i ? `− ${-v}` : num(v)) : i ? `+ ${v}` : v)).join(' ');
  const row = (r) => { let s = ''; r.forEach((v, j) => { if (v) s += `${s ? (v < 0 ? ' − ' : ' + ') : v < 0 ? '−' : ''}${Math.abs(v) === 1 ? '' : Math.abs(v)}x${sub[j]}`; }); return s || '0'; };
  const body = a[0].map((_, j) => text(x0 + j * (w + 4) + w / 2, 16, `∂/∂x${sub[j]}`)).join('') + a.map((r, i) => text(x0 - 12, y0 + i * (h + 4) + 22, `v${sub[i]}`, 'num', 'end') + r.map((v, j) => `<rect class="${i === j ? 'hit' : 'off'}" x="${x0 + j * (w + 4)}" y="${y0 + i * (h + 4)}" width="${w}" height="${h}" rx="4"/>${text(x0 + j * (w + 4) + w / 2, y0 + i * (h + 4) + 22, num(v), i === j ? 'num' : '')}`).join('')).join('');
  return [Math.max(280, x0 + n * (w + 4)), y0 + n * (h + 4) + 4, `The table of the derivatives of v. The diagonal is marked, and its sum is ${num(sum)}.`, body,
    `An example: v(x) = (${a.map(row).join(', ')}). Each row is a coordinate of v, and each column a direction. Only the marked boxes count: ${diagonal} = ${num(sum)}.`];
}

// ---- time from 0 on -----------------------------------------------------------------------------------
/** Is time 0 in? Read from the Lean itself: “t ≥ 0” and “Ici 0” hold it, “t > 0” does not, and “v x 0 =” is about time 0 alone. Clay’s solutions are for all t ≥ 0. */
export const zeroIn = (s) => (/≥ 0|Ici 0|NavierStokesExistenceAndSmoothness/.test(s) ? 'in' : /> 0/.test(s) ? 'out' : /\bx 0 =/.test(s) ? 'only' : null);
/** A set of times in the Lean: `Icc 0 T` with its end, `Ico 0 T` without it, or a set `J` that can be any. Else null. */
export function timesIn(s) {
  const m = s.match(/\b(Icc|Ico) 0 (T'?)(?![\w'])/);
  return m ? { to: m[2], last: m[1] === 'Icc' } : /(∈|×ˢ) J\b/.test(s) ? { J: true, last: true } : null;
}
function timeaxis({ rows, zoom, sets }, lean) {
  const x = (t) => 24 + t * 54, tick = (t, y) => path(`M${x(t)} ${y - 5} V${y + 5}`), ray = (y, from) => path(`M${from} ${y} H308 M300 ${y - 6} L309 ${y} L300 ${y + 6}`, 'line strong');
  if (zoom !== undefined) {
    need('timeaxis', lean, '‖l • u (l ^ 2 * t) (l • x)‖', '‖u (l ^ 2 * t) x‖'); if (zoom !== 2) throw new Error('the picture “timeaxis”: "zoom" can only be 2, else the arrows do not fit');
    const l = zoom, pairs = [0, 0.5, 1], axis = (y, s) => ray(y, x(0)) + upTo(6).map((t) => tick(t, y)).join('') + text(308, y - 14, s, 'num', 'end');
    return [320, 152, `The new flow at the times ${list(pairs.map((t) => num(t)))} is compared with the old flow at ${list(pairs.map((t) => num(l * l * t)))}.`, axis(36, 'new flow') + axis(110, 'old flow') + pairs.map((t) => full(x(t), 36) + full(x(l * l * t), 110) + arrow(x(t) + (x(l * l * t) - x(t)) * 0.12, 45, (x(l * l * t) - x(t)) * 0.76, 54)).join('') + upTo(6).map((t) => text(x(t), 136, t)).join(''),
      `An example with ℓ = ${l}. The energy of the new flow at time t is compared with that of the old flow at time ${l * l}t. So time ${num(pairs[1])} goes with time ${num(l * l * pairs[1])}, and time 1 with time ${l * l}.`];
  }
  // From 0 to an end that is in or out. The thin line is the time that is not in the set.
  const stretch = (y, to, last) => path(`M${x(to) + 6} ${y} H308`) + path(`M${x(0)} ${y} H${last ? x(to) : x(to) - 6}`, 'line strong') + full(x(0), y, 6) + (last ? full : empty)(x(to), y, 6);
  if (sets !== undefined) {
    need('timeaxis', lean, '(J : Set ℝ)'); if (sets !== true) throw new Error('the picture “timeaxis”: "sets" can only be true');
    const y = (i) => 34 + i * 46, name = (i, s) => text(x(0) - 14, y(i) - 14, s, 'num', 'start');
    return [320, 162, 'Three lines of time: all times from 0 on, the times from 0 to T with T, and the times from 0 to T without T.', name(0, 'J = [0, ∞)') + ray(y(0), x(0)) + full(x(0), y(0), 6) + name(1, 'J = [0, T]') + stretch(y(1), 3, true) + name(2, 'J = [0, T)') + stretch(y(2), 3, false) + text(x(0), y(2) + 24, 0) + text(x(3), y(2) + 24, 'T') + text(300, y(2) + 24, 't'),
      'Three examples of a set J, drawn thick: all times from 0 on, up to T with T, and up to T without T. A full dot is in, an empty one is out. J may also be another set of times.'];
  }
  if (!Array.isArray(rows) || !rows.length || rows.length > 3) throw new Error('the picture “timeaxis”: it needs "rows", one to three pairs [words, Lean], or "sets", or "zoom"');
  if (rows.some(([, s]) => timesIn(s))) return someTimes(rows, lean, { x, ray, stretch, tick });
  const zero = rows.map(([, s]) => { need('timeaxis', lean, squash(s)); return zeroIn(s) ?? (() => { throw new Error(`the picture “timeaxis”: “${s}” does not say what happens at time 0`); })(); });
  const y = (i) => 34 + i * 46, end = y(rows.length - 1);
  const body = rows.map(([s], i) => text(x(0) - 14, y(i) - 14, s, 'num', 'start') + (zero[i] === 'only' ? path(`M${x(0)} ${y(i)} H308`) : ray(y(i), x(0) + (zero[i] === 'out' ? 6 : 0))) + upTo(5).map((t) => (t ? tick(t, y(i)) : '')).join('') + (zero[i] === 'out' ? empty(x(0), y(i), 6) : full(x(0), y(i), 6))).join('') + upTo(5).map((t) => text(x(t), end + 24, t)).join('') + text(300, end + 24, 't');
  const says = { in: 'time 0 and every later time', out: 'every time after 0, but not time 0 itself', only: 'time 0 only' };
  const caption = rows.map(([s], i) => `${s === 'the equation' ? 'The equation' : s}: ${says[zero[i]]}.`).join(' ');
  return [320, end + 34, `Time from 0 on. ${caption}`, body, `${caption}${zero.some((z) => z !== 'only') ? ' The thick line goes on to the right without end.' : ''} Times before 0 play no part.`];
}

// Rows of which at least one is about a set of times that ends.
function someTimes(rows, lean, { x, ray, stretch, tick }) {
  const wrong = (why) => { throw new Error(`the picture “timeaxis”: ${why}`); }, y = (i) => 34 + i * 46, end = y(rows.length - 1);
  const all = rows.map(([, s]) => { need('timeaxis', lean, squash(s)); return timesIn(s) ?? { zero: zeroIn(s) ?? wrong(`“${s}” does not say at which times`) }; }), J = all.some((r) => r.J), later = all.some((r) => r.to === "T'");
  if (J && all.some((r) => r.to)) wrong('J can be any set of times, so it does not stand beside T');
  if (later) need('timeaxis', lean, "T' > T");
  const place = (r) => (r.to === "T'" ? 4 : 3), named = later || all.some((r) => r.to === 'T');
  const body = rows.map(([s], i) => { const r = all[i]; return text(x(0) - 14, y(i) - 14, s, 'num', 'start') + (r.to || r.J ? stretch(y(i), place(r), r.last) : r.zero === 'only' ? path(`M${x(0)} ${y(i)} H308`) + full(x(0), y(i), 6) : ray(y(i), x(0) + (r.zero === 'out' ? 6 : 0)) + (r.zero === 'out' ? empty : full)(x(0), y(i), 6)) + (later && r.to !== "T'" && r.zero !== 'only' ? '' : later ? tick(3, y(i)) : ''); }).join('')
    + text(x(0), end + 24, 0) + (named ? text(x(3), end + 24, 'T') : '') + (later ? text(x(4), end + 24, "T'") : '') + text(300, end + 24, 't');
  const says = (r) => (r.J ? 'every time in J' : r.to ? `the times from 0 to ${r.to}, ${r.last ? `with ${r.to}` : `but not ${r.to} itself`}` : { in: 'time 0 and every later time', out: 'every time after 0, but not time 0 itself', only: 'time 0 only' }[r.zero]);
  const caption = rows.map(([s], i) => `${s === 'the equation' ? 'The equation' : s}: ${says(all[i])}.`).join(' ');
  return [320, end + 34, `Time from 0 on. ${caption}`, body, `${caption} ${J ? 'The thick line is an example of J. It may be another set of times.' : later ? "T' is later than T. How much later is only an example." : 'Where T lies is only an example.'}`];
}

// ---- the energy ---------------------------------------------------------------------------------------
function energy({ show }, lean) {
  const base = 124, bar = (x, h, cls = 'in', w = 34) => `<rect class="${cls}" x="${r1(x)}" y="${r1(base - h)}" width="${w}" height="${r1(h)}"/>`;
  if (show === 'bound') {
    need('energy', lean, '∃ E, ∀ t ≥ 0', '‖v x t‖ ^ 2) < E');
    const v = [4, 3, 3.5, 2.5, 2, 1.5], E = 5, k = 20;
    return [320, 150, `Bars for the energy at the times 0 to 5, all below one line at the height E.`, v.map((a, t) => bar(44 + t * 45, a * k) + text(61 + t * 45, base + 17, t)).join('') + path(`M30 ${base} H314`) + path(`M30 ${base - E * k} H314`, 'line strong') + text(18, base - E * k + 5, 'E', 'num') + text(18, base + 17, 't'),
      'An example with invented heights. A bar is the energy at a time t. It may go up and down, but one line E lies above all the bars, also those further to the right. For each flow E may be another number.'];
  }
  if (show !== 'zoom') throw new Error(`the picture “energy”: "show" is ${show}, not bound or zoom`);
  need('energy', lean, 'l ^ (2 - (n : ℤ))');
  const l = 2, k = 44, e = [1, 2, 3].map((n) => zoomed(l, n));
  e.forEach((v, i) => { if (Math.abs(v - l ** (2 - (i + 1))) > 1e-12) throw new Error('the picture “energy”: the power of ℓ is not 2 − n'); });
  return [320, 168, `For ℓ = 2 the energy goes from 1 to ${list(e.map((v, i) => `${num(v)} in dimension ${i + 1}`))}.`, e.map((v, i) => { const x = 22 + i * 102; return bar(x, k, 'off') + bar(x + 40, v * k, 'hit') + text(x + 17, base - k - 6, 1) + text(x + 57, base - v * k - 6, num(v), 'num') + text(x + 37, base + 18, `n = ${i + 1}`, 'num') + text(x + 37, base + 34, `ℓ${['¹', '⁰', '⁻¹'][i]} = ${num(v)}`); }).join('') + path(`M10 ${base} H314`),
    `An example with ℓ = 2, where the old flow has energy 1 (the pale bar). In the plane, n = 2, the new flow has the same energy. In space, n = 3, it has half of it.`];
}

// ---- u′ = u² ------------------------------------------------------------------------------------------
const a = 2, sol = (t) => a / (1 - a * t); // the example of the cards
function blowup({ show }, lean) {
  need('blowup', lean, 'a / (1 - a * t)', 'HasDerivWithinAt u (u t ^ 2) (Ico 0 T) t');
  const top = 21, x = (t) => 40 + t * 440, y = (v) => 176 - (v / top) * 160, wall = 1 / a;
  const curve = path(`M${upTo(91).map((i) => (i / 90) * (wall - 1 / top)).map((t) => `${r1(x(t))} ${r1(y(sol(t)))}`).join(' L')}`, 'line strong');
  const frame = path(`M${x(0)} ${y(0)} H312 M${x(0)} ${y(0)} V8`) + path(`M${x(wall)} ${y(0)} V8`, 'line dash') + text(x(wall), y(0) + 18, '1/a = 0.5', 'num') + text(x(0) - 6, y(0) + 18, '0') + text(304, y(0) - 8, 't');
  const dots = (ts, high = (t) => num(sol(t))) => ts.map((t) => full(x(t), y(sol(t))) + text(x(t) - 9, y(sol(t)) - 6, high(t), 'num', 'end')).join('');
  if (show === 'T') {
    const all = [0.25, 0.5, 0.6], bar = (T, i) => { const yy = 30 + i * 40, ok = T <= wall; return path(`M${x(0)} ${yy} H${x(T) - 6}`, ok ? 'line strong' : 'line dash') + full(x(0), yy, 6) + empty(x(T), yy, 6) + text(x(0) + 8, yy - 11, `T = ${T}: ${ok ? 'possible' : 'no solution'}`, ok ? 'num' : '', 'start'); };
    return [320, 154, 'Solutions on [0, T) for T = 0.25 and T = 0.5 are possible. For T = 0.6 there is none.', all.map(bar).join('') + path(`M${x(wall)} 8 V126`, 'line dash') + text(x(wall), 144, '1/a = 0.5', 'num') + text(x(0), 144, '0'),
      'The example a = 2. Each line is an interval from 0 up to T, and the empty dot says that T itself is left out. T may be 1/a, and it may not be more.'];
  }
  const views = {
    slope() { const ts = [0, 0.25], tan = (t, d) => path(`M${r1(x(t - d))} ${r1(y(sol(t) - d * sol(t) ** 2))} L${r1(x(t + d * 1.6))} ${r1(y(sol(t) + d * 1.6 * sol(t) ** 2))}`); return [dots(ts) + tan(0.25, 0.14) + path(`M${x(0)} ${r1(y(a))} L${r1(x(0.2))} ${r1(y(a + 0.2 * a * a))}`), `The curve of a solution with a = 2. At t = 0 its value is 2 and its slope ${sol(0) ** 2}. At t = 0.25 its value is 4 and its slope ${sol(0.25) ** 2}.`, `The example a = 2. The thin lines show the slope at two times. At t = 0 the value is ${sol(0)} and the slope ${sol(0) ** 2}. At t = 0.25 the value is ${sol(0.25)} and the slope ${sol(0.25) ** 2}. The slope is always the square of the value.`]; },
    points() { const ts = [0, 0.25, 0.4]; return [dots(ts), `The curve a/(1 − at) for a = 2, with the values ${list(ts.map((t) => `${num(sol(t))} at t = ${t}`))}.`, `The example a = 2: the curve 2/(1 − 2t). Its values are ${list(ts.map((t) => `${num(sol(t))} at t = ${t}`))}. Part 1 says that every solution lies on this curve, as long as it lasts.`]; },
    grow() { const ts = [0.25, 0.4, 0.45]; return [dots(ts), `The curve a/(1 − at) for a = 2 goes up without end before the line at 0.5. Its values are ${list(ts.map((t) => `${num(sol(t))} at t = ${t}`))}.`, `The example a = 2. The values are ${list(ts.map((t) => `${num(sol(t))} at t = ${t}`))}. Even closer, they are ${list([0.49, 0.499].map((t) => `${num(sol(t))} at ${t}`))}. The curve never touches the dashed line at 1/a.`]; },
  };
  const [more, label, caption] = pick('blowup', 'show', views, show)();
  return [320, 200, label, frame + curve + more, caption];
}

// ---- functions of one variable ------------------------------------------------------------------------
/** ∫ of g(r) over the plane, for a function of the distance r that is 0 for r ≥ 1. */
export const disc = (g, n = 20000) => { let s = 0; for (let i = 0; i < n; i++) { const r = (i + 0.5) / n; s += g(r) * 2 * Math.PI * r / n; } return s; };
/** ∫ of g(r) over space, for a function that is 0 for r ≥ 1. */
export const ball = (g, n = 20000) => { let s = 0; for (let i = 0; i < n; i++) { const r = (i + 0.5) / n; s += g(r) * 4 * Math.PI * r * r / n; } return s; };
/** ∫|u|⁴ / (∫|u|² ∫|Du|²) for u = ((1 − r²)ᵏ, 0) in the unit disc. A field with one coordinate has |Du| = |∇|. */
export const ratio = (k) => disc((r) => (1 - r * r) ** (4 * k)) / (disc((r) => (1 - r * r) ** (2 * k)) * disc((r) => (2 * k * r * (1 - r * r) ** (k - 1)) ** 2));
const graph = (f, x, y, from, to, n = 120) => upTo(n + 1).map((i) => from + ((to - from) * i) / n).map((t) => `${r1(x(t))} ${r1(y(f(t)))}`).join(' L');
const PROFILES = {
  support(lean) {
    need('profile', lean, 'HasCompactSupport'); const v = /HasCompactSupport (\w)/.exec(lean)[1], one = (y0, f, s, cls) => { const x = (t) => 160 + t * 60, y = (q) => y0 - q * 48; return path(`M8 ${y0} H312`, 'off') + path(`M${graph(f, x, y, -2.5, 2.5)}`, cls) + text(10, y0 - 34, s, 'num', 'start') + [-1, 1].map((t) => path(`M${x(t)} ${y0 - 4} V${y0 + 4}`)).join(''); };
    return [320, 162, `Two curves of the size of ${v}. The first is exactly 0 outside a region. The second becomes small, but never 0.`, one(62, bump, 'allowed', 'line strong') + one(142, (t) => Math.exp(-t * t), 'not allowed', 'line strong'),
      `A cut through two examples: the curve is the size of ${v}. The upper one is exactly 0 to the left and right of the two small marks. The lower one becomes very small far away, but it is nowhere 0.`];
  },
  powers(lean) {
    need('profile', lean, '‖u x‖ ^ '); const ks = [...new Set([...lean.matchAll(/‖u x‖ \^ (\d)/g)].map((m) => Number(m[1])))].sort(), space = /Space 3 →/.test(lean), x = (r) => 34 + r * 200, y = (q) => 126 - q * 110;
    const sums = ks.map((k) => (space ? ball : disc)((r) => bump(r) ** k)), up = (k) => `|u|${'⁰¹²³⁴⁵⁶⁷⁸⁹'[k]}`, styles = [...(ks.length > 1 ? ['line', 'line dash'] : ['line dash']), 'line strong'], where = space ? 'from the middle of a ball to its surface at distance 1' : 'from the middle of the disc to its edge at distance 1';
    if (ks.length > 2) throw new Error('the picture “profile”: more than two powers of |u| in this Lean');
    return [320, 154, `The length |u| and its powers ${list(ks.map(up))}, ${where}. The integrals are about ${list(sums.map((v) => num(v)))}.`, [1, ...ks].map((k, i) => path(`M${graph((r) => bump(r) ** k, x, y, 0, 1)}`, styles[i])).join('') + path(`M${x(0)} ${y(0)} H312 M${x(0)} ${y(0)} V8`) + [1, ...ks].map((k, i) => path(`M196 ${22 + i * 22} H226`, styles[i]) + text(234, 27 + i * 22, k === 1 ? '|u|' : up(k), 'num', 'start')).join('') + text(x(0), 146, '0') + text(x(1), 146, '1') + text(296, 146, 'distance', '', 'end'),
      `${space ? 'An example' : 'The example of this card'}, ${where}. ${ks.length > 1 ? 'The powers are' : 'The power is'} taken at each point. Added up over ${space ? 'all of space' : 'the plane'}, ${list(ks.map((k, i) => `${up(k)}${i ? '' : ' gives'} about ${num(sums[i])}`))}.`];
  },
  slope(lean) {
    need('profile', lean, '‖fderiv ℝ u x‖ ^ 2'); const d = (r) => (r < 1 ? 4 * r * (1 - r * r) : 0), x = (r) => 34 + r * 200, y = (q) => 126 - q * 45, total = disc((r) => d(r) ** 2);
    return [320, 154, `The length |u| and the square of its slope, from the middle of the disc to its edge. The integral of the square is about ${num(total)}.`, path(`M${graph((r) => d(r) ** 2, x, y, 0, 1)} Z`, 'in') + path(`M${graph(bump, x, y, 0, 1)}`) + path(`M${x(0)} ${y(0)} H312 M${x(0)} ${y(0)} V8`) + path('M238 22 H264') + text(272, 27, '|u|', 'num', 'start') + '<rect class="in" x="238" y="38" width="26" height="12"/>' + text(272, 49, '|Du|²', 'num', 'start') + text(x(0), 146, '0') + text(x(1), 146, '1') + text(296, 146, 'distance', '', 'end'),
      `The example of this card, from the middle of the disc to its edge at distance 1. |Du|² is 0 in the middle, where |u| is flat, and large where |u| falls fast. Added up over the plane it gives about ${num(total)}.`];
  },
  ratio(lean) {
    need('profile', lean, '∃ C : ℝ, ∀ u'); const ks = [2, 3, 4, 6], v = ks.map((k) => ratio(k)), C = 0.2, k = 520, base = 130;
    if (Math.max(...v) >= C) throw new Error('the picture “profile”: C is too small for one of the examples');
    return [320, 156, `For four fields, the smallest C that would do is ${list(v.map((q) => num(q, 3)))}. The line is at ${C}.`, v.map((q, i) => `<rect class="in" x="${52 + i * 66}" y="${r1(base - q * k)}" width="44" height="${r1(q * k)}"/>${text(74 + i * 66, base - q * k - 6, num(q, 3), 'num')}${text(74 + i * 66, base + 18, `field ${i + 1}`)}`).join('') + path(`M36 ${base} H314`) + path(`M36 ${base - C * k} H314`, 'line strong') + text(20, base - C * k + 5, 'C', 'num'),
      `Four examples: u = ((1 − r²)ᵏ, 0) in the unit disc, with k = ${list(ks)}. A bar is the smallest C for which the claim is true for that field. The line at ${C} is above these four. The theorem says that some line is above the bars of all fields.`];
  },
  decay(lean) {
    need('profile', lean, '^ K'); const time = lean.includes('+ t) ^ K'), K = 3, C = 4, good = (t) => Math.exp(-t * t), bad = (t) => 1 / (1 + t * t), lid = (t) => C / (1 + t) ** K, x = (t) => 34 + t * 68, y = (q) => 128 - Math.min(q, 1.12) * 104;
    if (upTo(4000).some((i) => good(i / 100) > lid(i / 100)) || !(bad(4) > lid(4))) throw new Error('the picture “profile”: the examples are wrong');
    const D = [1, 2, 3, 4], what = time ? '|x| + t' : '|x|';
    return [320, 158, `A curve that stays below the limit 4/(1 + ${what})³, and one that comes out above it.`, path(`M${x(0)} ${y(0)} L${graph(lid, x, y, 0, 4)} L${x(4)} ${y(0)} Z`, 'in') + path(`M${graph(good, x, y, 0, 4)}`, 'line strong') + path(`M${graph(bad, x, y, 0, 4)}`, 'line dash') + path(`M${x(0)} ${y(0)} H314 M${x(0)} ${y(0)} V8`) + [0, ...D].map((t) => text(x(t), 146, t)).join('') + path('M170 20 H198', 'line strong') + text(206, 25, 'passes', 'num', 'start') + path('M170 42 H198', 'line dash') + text(206, 47, 'fails', '', 'start') + '<rect class="in" x="170" y="58" width="28" height="12"/>' + text(206, 69, 'room', '', 'start') + text(314, 100, what, '', 'end'),
      `An example with K = 3 and C = 4, drawn over ${what}. The room below the limit is coloured. The thick curve stays in it. The dashed curve is 1/(1 + s²), where s is ${what}. It comes out, and with a larger C only later. The condition asks this for every K.`];
  },
  pressure(lean) {
    need('profile', lean, '(fun _ t => t • c) p', 'c ≠ 0 →'); const x = (t) => 34 + t * 88, y = (q) => 22 - q * 32;
    return [320, 152, 'The pressure that is needed falls from 0 to −3 over three tiles. A pressure that repeats would have to be the same at 0, 1, 2 and 3.', path(`M${x(0)} ${y(0)} L${x(3)} ${y(-3)}`, 'line strong') + upTo(4).map((t) => path(`M${x(t)} 10 V126`, 'off') + full(x(t), y(-t)) + text(x(t) + 9, y(-t) - 4, num(-t), 'num', t === 3 ? 'middle' : 'start') + text(x(t), 144, t)).join('') + path(`M${x(0)} ${y(0)} H${x(3)}`, 'line dash'),
      'A cut in the direction of c, with |c| = 1. To push the fluid all the time, the pressure must fall by 1 from tile to tile, as the thick line does. A pressure that repeats has the same value at 0, 1, 2 and 3, as on the dashed line.'];
  },
  carry(lean) {
    need('profile', lean, 'inner ℝ (fderiv ℝ v x (u x)) (v x) = 0'); const d = (t) => (Math.abs(t) < 1 ? -4 * t * (1 - t * t) * bump(t) : 0), x = (t) => 160 + t * 120, y = (q) => 82 - q * 56, n = 20000, sum = (from) => { let s = 0; for (let i = 0; i < n; i++) s += d(from + (i + 0.5) / n) / n; return s; }, l = sum(-1), r = sum(0);
    if (Math.abs(l + r) > 1e-6) throw new Error('the picture “profile”: the two areas are not equal');
    return [320, 160, `The product of v′ and v: its area is ${num(l)} on the left and ${num(r)} on the right.`, path(`M${graph(d, x, y, -1, 0)} L${x(0)} ${y(0)} Z`, 'in') + path(`M${x(0)} ${y(0)} L${graph(d, x, y, 0, 1)} Z`, 'hit') + path(`M${graph(bump, x, y, -1.2, 1.2)}`, 'line dash') + path(`M12 ${y(0)} H308`) + text(x(-0.45), y(0) + 20, `+${num(l)}`, 'num') + text(x(0.45), y(0) - 10, num(r), 'num') + text(x(0) + 8, y(1) - 4, 'v', '', 'start'),
      `The simplest example: one dimension, where divergence 0 means that u is constant, here u = 1. The dashed curve is v. The coloured areas are v′·v. Where v rises the product is positive, where v falls it is negative. The areas ${num(l)} and ${num(r)} cancel.`];
  },
};
const profile = ({ show }, lean) => pick('profile', 'show', PROFILES, show)(lean);

// ---- two solutions with the same data -----------------------------------------------------------------
function shared(p, lean) {
  const m = [...squash(lean).matchAll(/\(h[vw] : NavierStokesExistenceAndSmoothnessPeriodic (\S+) (\S+) (\S+) (\S+) (\S+)\)/g)].map((q) => q.slice(1));
  if (m.length !== 2) throw new Error('the picture “shared”: there are not two solutions in this Lean');
  const same = m[0].filter((s, i) => i < 3 && s === m[1][i]); if (same.length !== 3 || m[0][3] === m[1][3] || m[0][4] === m[1][4]) throw new Error('the picture “shared”: the two solutions must have the same first three things and two different others');
  const name = (s) => (s === 'nu' ? 'ν' : s), b = (x, y, w, h, one, two, cls) => `<rect class="${cls}" x="${x}" y="${y}" width="${w}" height="${h}" rx="6"/>${text(x + w / 2, y + 21, one, 'num')}${text(x + w / 2, y + 39, two)}`;
  return [320, 142, `Both solutions have the same ${list(same.map(name))}. One has ${m[0][3]} and ${m[0][4]}, the other ${m[1][3]} and ${m[1][4]}.`, b(40, 4, 240, 50, same.map(name).join(', '), 'viscosity, start and force: the same', 'hit') + arrow(110, 58, -20, 24) + arrow(210, 58, 20, 24) + b(8, 88, 144, 50, `${m[0][3]}, ${m[0][4]}`, 'one solution', 'in') + b(168, 88, 144, 50, `${m[1][3]}, ${m[1][4]}`, 'another solution', 'in'),
    `The names are those in the two conditions of the Lean. The upper box is the same for both. Below, ${m[0][3]} and ${m[1][3]} are the velocities, and ${m[0][4]} and ${m[1][4]} the pressures. The theorem says only that ${m[0][3]} and ${m[1][3]} are equal.`];
}

const NEEDS = { flow: ['f'], step: [], tiles: ['show'], terms: ['show'], matrix: ['a'], timeaxis: [], energy: ['show'], blowup: ['show'], profile: ['show'], shared: [] };
export const flows = Object.fromEntries(Object.entries({ flow, step, tiles, terms, matrix, timeaxis, energy, blowup, profile, shared }).map(([type, draw]) => [type, { needs: NEEDS[type], draw }]));
