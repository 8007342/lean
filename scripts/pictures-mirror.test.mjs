// node --test scripts/     The pictures about a flow that is its own mirror picture: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { LATER, across, along, carried, mirror, mirrors, symmetric, through, whirls } from './pictures/mirror.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(mirrors, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), near = (a, b, e = 1e-4) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

const solves = (f, nu, press) => { const h = 1e-3, at = [0.17, 0.31], t = 0.4, d = (g, i) => { const q = (s) => at.map((v, j) => (j === i ? v + s : v)); return (g(q(h)) - g(q(-h))) / (2 * h); }, lap = (g) => [0, 1].reduce((s, i) => { const q = (e) => at.map((v, j) => (j === i ? v + e : v)); return s + (g(q(h)) + g(q(-h)) - 2 * g(at)) / h ** 2; }, 0);
  near(d((x) => f(x, t)[0], 0) + d((x) => f(x, t)[1], 1), 0, 1e-3); for (const i of [0, 1]) { const v = f(at, t), g = (x) => f(x, t)[i]; near((f(at, t + h)[i] - f(at, t - h)[i]) / (2 * h) + v[0] * d(g, 0) + v[1] * d(g, 1), nu * lap(g) - d((x) => press(x, t), i), 1e-2); } };
test('the flows are those of the Lean tests, and they solve the equations', () => {
  const s = source('Mirror/Test.lean'), a = source('Mirror/Attack.lean'), P = Math.PI, press = (nu) => ([x, y], t) => 0.25 * Math.exp(-16 * P ** 2 * nu * t) * (Math.cos(4 * P * x) + Math.cos(4 * P * y));
  for (const part of ['Real.exp (-(8 * Real.pi ^ 2 * nu * t)) • !₂[Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1), -(Real.cos (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1))]', '!₂[0, Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * x 0)]', '!₂[Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.cos (2 * Real.pi * x 1), 0]']) assert.ok(s.includes(part), part);
  assert.ok(a.includes('taylorGreen nu (x - t • EuclideanSpace.single 1 1) t + EuclideanSpace.single 1 1'));
  for (const nu of [0, 0.01]) { solves(whirls(nu), nu, press(nu)); solves(along(nu), nu, () => 0); solves(across(nu), nu, () => 0); solves(carried(nu), nu, ([x, y], t) => press(nu)([x, y - t], t)); }
});
test('the mirror is that of the Lean, and only a start that is its own mirror picture has the walls', () => {
  assert.deepEqual(mirror(0, [1, 2, 3]), [-1, 2, 3]); assert.deepEqual(mirror(2, [1, 2, 3]), [1, 2, -3]); assert.deepEqual(mirror(0, [0, 5]), [0, 5]);
  for (const nu of [0, 0.02]) for (const t of [0, LATER, 1]) { for (const [f, k] of [[whirls(nu), 0], [whirls(nu), 1], [along(nu), 0], [carried(nu), 0]]) { assert.ok(symmetric(f, k, t)); for (const c of [0, 0.5]) assert.equal(through(f, k, c, t), 0); } for (const [f, k] of [[along(nu), 1], [across(nu), 0], [carried(nu), 1]]) { assert.ok(!symmetric(f, k, t)); assert.ok(through(f, k, 0, t) > 0.1); } }
  const f = carried(0); near(f([0.25, 0], 0)[0], 1); near(f([0.25, 0], LATER)[0], 0); assert.ok(through(whirls(0), 0, 0.25) > 0.99, 'other planes are no walls');
});
test('the walls do not brake: the arrows on them are as long as the longest between them', () => {
  const g = whirls(0), top = (x) => Math.max(...Array.from({ length: 41 }, (_, i) => Math.hypot(...g([x, i / 40], 0)))); for (const x of [0, 0.5]) near(top(x), 1); for (const x of [0.1, 0.25, 0.4]) assert.ok(top(x) <= 1 + 1e-9);
  for (const [f, i] of [[g, 1], [along(0), 1], [carried(0), 1]]) for (const c of [0, 0.5]) near(f([c + 1e-4, 0.2], 0.1)[i] - f([c - 1e-4, 0.2], 0.1)[i], 0, 1e-9);
});
test('another claim has another picture, or none', () => {
  no('reflect', 'then -x i', 'then x i'); no('onedirection', '(k : Fin n)', '(k : ℕ)'); no('ownpicture', '= mirror k (u₀ x)', '= u₀ x'); no('staysso', '∀ t ∈ Icc 0 T', '∃ t ∈ Icc 0 T'); no('twoplanes', 'x k = 1 / 2', 'x k = 1 / 3'); no('slides', 'v x t k = 0', 'v x t = 0'); no('besides', '(hstart : ∀ x', '(hstart : ∃ x');
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(mirrors).sort());
  for (const { id, n, p, svg } of drawn) {
    const where = `${id}, card ${n}, ${p.type}`, [, w, h] = svg.match(/viewBox="0 0 (\S+) (\S+)"/).map(Number); assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /not in this Lean/, where); assert.doesNotMatch(svg, /NaN|undefined|Infinity/, where);
    for (const s of svg.match(/<figcaption>([\s\S]*)<\/figcaption>/)[1].split(/(?<=[.?!])\s+/)) assert.ok(s.split(/\s+/).length <= 25, `${where}: ${s}`);
    for (const [, d] of svg.matchAll(/ d="([^"]+)"/g)) for (const [, x, y] of d.matchAll(/[ML](-?[\d.]+) (-?[\d.]+)/g)) assert.ok(+x >= 0 && +x <= w && +y >= 0 && +y <= h, `${where}: a line at ${x}, ${y}`);
    for (const [, x, y, a, b] of svg.matchAll(/<rect class="[^"]*" x="([^"]+)" y="([^"]+)" width="([^"]+)" height="([^"]+)"/g)) assert.ok(+x >= 0 && +x + +a <= w && +y >= 0 && +y + +b <= h, `${where}: a box at ${x}, ${y}`);
    for (const [, x, y, anchor, cls, s] of svg.matchAll(/<text x="([^"]+)" y="([^"]+)" text-anchor="(\w+)"(?: class="(\w+)")?>([^<]*)</g)) {
      const l = s.length * (cls === 'num' ? 7.4 : 6.8), from = anchor === 'start' ? +x : anchor === 'end' ? +x - l : +x - l / 2; assert.ok(from >= -1 && from + l <= w + 1 && +y <= h - 2, `${where}: “${s}” does not fit`);
    }
  }
});
