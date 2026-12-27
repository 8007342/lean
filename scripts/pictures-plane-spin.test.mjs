// node --test scripts/     The pictures about the greatest spin in the plane: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { waveSpin } from './pictures/flows.mjs';
import { driftSpin, left, planeSpin, range, stretchSpin } from './pictures/plane-spin.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(planeSpin, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.find((x) => x.p.type === type), near = (a, b, e = 1e-4) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`), P = 2 * Math.PI, source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture({ type }, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

test('the carried spin is that of the Lean test', () => {
  for (const t of [0, 0.3, 0.5]) for (const y of [0, 0.2, 0.7]) near(driftSpin(t)(y), -P * Math.cos(P * (y - t)));
  assert.ok(source('PlaneSpin/Attack.lean').includes('vorticity (drift · t) x = -(2 * Real.pi * Real.cos (2 * Real.pi * (x 1 - t)))')); near(driftSpin(0)(0), -P); near(driftSpin(0.5)(0), P);
});
test('the spin of the flow in space grows as the Lean test says', () => {
  assert.ok(source('HeightIndep/Test.lean').includes('!₂[Real.sin (2 * Real.pi * x 1), 0, Real.sin (2 * Real.pi * (x 0 - t * Real.sin (2 * Real.pi * x 1)))]'));
  for (const t of [0, 0.5, 2]) { near(stretchSpin(t), Math.hypot(P * P * t, P, P), 1e-3); assert.ok(stretchSpin(t) >= P * P * t); }
});
test('the crossed waves fade as friction says, and their range gets narrower', () => {
  const e = 1e-3, nu = 0.01, w = (x, y, t) => left(nu, t) * waveSpin(x, y); // carried by nothing: the waves flow along the lines of equal spin
  for (const [x, y, t] of [[0.1, 0.3, 0], [0.7, 0.2, 2]]) near((w(x, y, t + e) - w(x, y, t - e)) / (2 * e), nu * ((w(x + e, y, t) + w(x - e, y, t) + w(x, y + e, t) + w(x, y - e, t) - 4 * w(x, y, t)) / e ** 2), 1e-3);
  near(range(nu, 0)[1], 2 * P); near(range(nu, 0)[0], -2 * P); assert.ok(range(nu, 3)[1] < range(nu, 1)[1]); assert.deepEqual(range(0, 3), range(0, 1));
});
test('another claim has another picture, or none', () => {
  no('ranges', '∀ x, m ≤ vorticity (v · t) x', '∃ x, m ≤ vorticity (v · t) x'); no('cools', 'vorticity (v · t) x ≤ M', 'vorticity (v · t) x ≤ 2 * M'); no('carried', '∀ x, m ≤ vorticity (v · s) x', 'm ≤ vorticity (v · s) x'); no('pulled', 'Space 2', 'Space 3'); no('spots', 'vorticity (v · s) x', 'v x s');
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(planeSpin).sort());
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
