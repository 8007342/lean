// node --test scripts/     The pictures about the spin of a flow: what they compute, what they refuse, and that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { curl, layerSpin, place, rotation, spin, totalOf } from './pictures/spin.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(spin, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.find((x) => x.p.type === type), close = (a, b) => a.forEach((v, i) => assert.ok(Math.abs(v - b[i]) < 1e-6, `${a} is not ${b}`));

test('a solid turn about a has the curl 2a, and a flow along a gradient has none', () => {
  for (const a of [[1, 0, 0], [0, 1, 0], [0, 0, 1], [0.3, -2, 1.5]]) close(curl(rotation(a), [0.4, 0.1, -0.7]), a.map((v) => 2 * v));
  close(curl(([x, y, z]) => [y * z, x * z, x * y], [0.4, 0.1, -0.7]), [0, 0, 0]);
  assert.match(of('paddle').svg, /curl \(0, 0, 2\)/); assert.match(of('paddle').svg, /curl \(2, 0, 0\)/);
  assert.throws(() => cardPicture({ type: 'paddle', axes: [1, 1] }, of('paddle').text), /two different axes/);
  assert.throws(() => cardPicture({ type: 'paddle', axes: [3, 1] }, of('paddle').text.replace('single 1 1) 2 -', 'single 2 1) 1 -')), /not in this Lean/);
});
test('the three axes are drawn as a right hand', () => { const [a, b, c] = [[1, 0, 0], [0, 1, 0], [0, 0, 1]].map(place); assert.ok(b[0] > 0 && c[1] < 0 && a[0] < 0 && a[1] > 0); }); // forwards, so down and to the left; y counts down
test('the layers spin as the Lean test says', () => {
  const nu = 1 / (4 * Math.PI ** 2), v = (t) => ([, y]) => [Math.exp(-4 * Math.PI ** 2 * nu * t) * Math.sin(2 * Math.PI * y), 0, 0];
  for (const y of [0, 1 / 8, 1 / 6, 1 / 4]) for (const t of [0, 0.5, 2]) assert.ok(Math.abs(Math.hypot(...curl(v(t), [0.2, y, 0.9])) - layerSpin(y, t)) < 1e-5);
  assert.match(readFileSync(join(ROOT, 'lean/LeanBoard/BKM/CriterionTest.lean'), 'utf8'), /theorem curl_layers /);
});
test('the totals are the integrals of the two curves', () => {
  for (const [k, f] of [['root', (s) => 1 / Math.sqrt(1 - s)], ['over', (s) => 1 / (1 - s)]]) { const n = 20000, t = 0.75; let sum = 0; for (let i = 0; i < n; i++) sum += (f(((i + 0.5) * t) / n) * t) / n; assert.ok(Math.abs(sum - totalOf[k](t)) < 1e-6, k); }
  assert.ok(totalOf.root(1 - 1e-12) < 2); assert.ok(totalOf.over(1 - 1e-12) > 27);
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(spin).sort());
  for (const { id, n, p, svg } of drawn) {
    const where = `${id}, card ${n}, ${p.type}`, [, w, h] = svg.match(/viewBox="0 0 (\S+) (\S+)"/).map(Number); assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /not in this Lean/, where); assert.doesNotMatch(svg, /NaN|undefined|Infinity/, where);
    for (const [, d] of svg.matchAll(/ d="([^"]+)"/g)) for (const [, x, y] of d.matchAll(/[ML](-?[\d.]+) (-?[\d.]+)/g)) assert.ok(+x >= 0 && +x <= w && +y >= 0 && +y <= h, `${where}: a line at ${x}, ${y}`);
    for (const [, x, y, anchor, cls, s] of svg.matchAll(/<text x="([^"]+)" y="([^"]+)" text-anchor="(\w+)"(?: class="(\w+)")?>([^<]*)</g)) {
      const l = s.length * (cls === 'num' ? 7.4 : 6.8), from = anchor === 'start' ? +x : anchor === 'end' ? +x - l : +x - l / 2; assert.ok(from >= -1 && from + l <= w + 1 && +y <= h - 2, `${where}: “${s}” does not fit`);
    }
  }
});
