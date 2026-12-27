// node --test scripts/     The pictures about an approximate flow as a certificate: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { EXAMPLE, LAYERS, bounds, certificate, missedBy, rule, seen, sizeOf, terms } from './pictures/certificate.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(certificate, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type, show) => drawn.find((x) => x.p.type === type && x.p.show === show), near = (a, b, e = 1e-6) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`), mean = (f, k = 24) => { let s = 0; for (let i = 0; i < k; i++) s += f((i + 0.5) / k); return s / k; };
const example = readFileSync(join(ROOT, 'lean/LeanBoard/Certificate/Example.lean'), 'utf8'), P = 2 * Math.PI, no = (p, x, from, to, why = /not in this Lean/) => { assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(p, x.text.replaceAll(from, to)), why, `${p.type}: ${to}`); };

test('the exact layers miss nothing, and the terms are derivatives of the layers', () => {
  const e = 1e-4; for (const kind of ['exact', 'rough']) for (const [nu, t] of [[0.01, 2], [0.1, 0.1]]) {
    const w = (s, y) => LAYERS[kind](nu, s) * Math.sin(P * y), T = terms(nu, t, kind); near(T.change, (w(t + e, 0.25) - w(t - e, 0.25)) / (2 * e), 1e-5); near(T.rub, (-nu * (w(t, 0.25 + e) - 2 * w(t, 0.25) + w(t, 0.25 - e))) / e ** 2, 1e-5); near(T.all, T.change + T.rub);
  }
  near(terms(0.01, 2, 'exact').all, 0, 1e-15); near(LAYERS.rough(0.01, 0), LAYERS.exact(0.01, 0)); assert.match(of('missed').svg, /0 for the exact one and −0\.31 for the other/);
});
test('the size has the values and the slopes in it', () => {
  for (const k of [1, 4]) { near(sizeOf(0.1, k).values, mean((y) => (0.1 * Math.sin(P * k * y)) ** 2)); near(sizeOf(0.1, k).slopes, mean((y) => (0.1 * P * k * Math.cos(P * k * y)) ** 2)); }
  no({ type: 'sized' }, of('sized'), '‖u x‖ ^ 2', '‖u x‖');
});
test('the numbers are those of the Lean example', () => {
  assert.match(example, /`G = 19\/10`, `H = 12`, `R = 1\/3` and `T = 7\/100`; the time needed is `E\/2 = 27\/400 = 0\.0675`/); assert.match(example, /\(G := 19 \/ 10\) \(H := 12\)\s+\(R := 1 \/ 3\)/); assert.match(example, /\(T := 7 \/ 100\) \(w := approx \(3 \/ 10\)\)/);
  assert.deepEqual(EXAMPLE, { G: 19 / 10, H: 12, R: 1 / 3, T: 7 / 100 }); const b = bounds(0.3); assert.deepEqual([b.G, b.H, b.T], [1.9, 12, 0.07]); near(b.E, 27 / 200);
  const r = rule('room', of('room').text); near(r.left(EXAMPLE, 1), Math.exp(2.282) * 0.07); near(r.left(EXAMPLE, 1), 0.686, 1e-3); assert.equal(r.allowed(1), 16); assert.equal(r.allowed(0.5), 4); assert.ok(r.left(bounds(0.4), 1) > 16); assert.match(of('until').svg, />0\.0675</);
  // The residual, component by component, as `residual_eq` has it.
  for (const a of [0.3, 1]) near(missedBy(a, 0), mean((x) => mean((y) => mean((z) => { const q = [x, y, z]; return [0, 1, 2].reduce((s, i) => s + (a * a * P * Math.cos(P * q[(i + 1) % 3]) * Math.sin(P * q[(i + 2) % 3])) ** 2, 0); }, 8), 8), 8)); assert.match(example, /\(a \* left t\) \^ 2 \* \(2 \* Real\.pi\) \*\s+\(Real\.cos \(2 \* Real\.pi \* x \(i \+ 1\)\) \* Real\.sin \(2 \* Real\.pi \* x \(i \+ 1 \+ 1\)\)\)/);
});
test('a grid can miss the steepness altogether', () => { const { slope, grid } = seen(4); assert.equal(grid.length, 8); for (const s of grid) near(slope(s), 0); near(slope(0), 0.8 * Math.PI); });
test('another Lean gives another picture, or none', () => {
  const x = of('room'); no({ type: 'room' }, x, '< 16 * nu ^ 2', '≤ 16 * nu ^ 2'); no({ type: 'room' }, x, '3 * R / nu * T', '3 * R * T'); no({ type: 'room' }, x, '< 16 *', '< 200 *', /one example must pass/); assert.match(cardPicture({ type: 'room' }, x.text.replace('16 * nu', '20 * nu')), /allowed number 20\./);
  no({ type: 'swells' }, x, '2 * H', 'H'); assert.notEqual(cardPicture({ type: 'swells' }, x.text.replace('4 * G', '6 * G')), of('swells').svg);
  no({ type: 'roofs', show: 'steep' }, x, '∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G', '∃ x, ‖fderiv ℝ (w · t) x‖ ≤ G'); no({ type: 'roofs', show: 'bent' }, x, '≤ H', '≤ G'); no({ type: 'leftover' }, x, '‖residual nu T w q x t‖ ^ 2', '‖residual nu T w q x t‖'); no({ type: 'gaps' }, x, '∀ x, ‖fderiv ℝ (w · t)', '‖fderiv ℝ (w · t)');
  no({ type: 'until' }, x, '^ 3) < T', '^ 3) ≤ T'); no({ type: 'missed' }, of('missed'), '- nu •', '+ nu •');
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(certificate).sort()); assert.ok(['steep', 'bent'].every((s) => of('roofs', s)));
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
