// node --test scripts/     The pictures about two flows that start near each other: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { STEEP, bound, distance, layers, nearby, peak, whenLarge } from './pictures/nearby.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(nearby, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), near = (a, b, e = 1e-4) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

const mean = (f, k = 400) => { let s = 0; for (let i = 0; i < k; i++) s += f((i + 0.5) / k); return s / k; };
test('the flows are those of the Lean test, and the distance is their integral', () => {
  const t = source('Stability/Test.lean'); for (const s of ['!₂[a, Real.sin (2 * Real.pi * (x 0 - a * t))]', '!₂[0, Real.sin (2 * Real.pi * x 0)]', 'let t := 1 / (2 * |a|)', '= a ^ 2 + 2']) assert.ok(t.includes(s), s);
  for (const a of [0.2, 0.05]) for (const s of [0, 1.3]) near(distance(a, s), mean((x) => (layers(a)(x, s)[0] - layers(0)(x, s)[0]) ** 2 + (layers(a)(x, s)[1] - layers(0)(x, s)[1]) ** 2), 1e-9);
  for (const a of [0.2, 0.1, 0.05]) { near(distance(a, 0), a * a); near(distance(a, whenLarge(a)), a * a + 2); }
});
test('the bound is that of the theorem, and it is never broken', () => { near(bound(0.1, 0.4), 0.01 * Math.exp(4 * Math.PI * 0.4)); near(STEEP, 2 * Math.PI); for (const a of [0.05, 0.2, 1]) for (let t = 0; t < 5; t += 0.05) assert.ok(distance(a, t) <= bound(a, t) + 1e-12); });
test('a peak can hide in the integral', () => { const p = peak(0.5, 0.01); near(mean((x) => p.f(x) ** 2, 40000), 0.01, 1e-7); near(p.f(0.5), 0.5); assert.equal(p.f(0.3), 0); });
test('another claim has another picture, or none', () => {
  no('pair', 'nu w₀ w q', 'nu w₀ w p'); no('slopes', '∀ x, ‖fderiv ℝ (w · t) x‖', '∀ x, ‖fderiv ℝ (v · t) x‖'); no('average', '‖v x t - w x t‖ ^ 2', '‖v x t - w x t‖'); no('grows', '2 * G * t', 'G * t'); no('later', '‖u₀ x - w₀ x‖ ^ 2', '‖u₀ x - w₀ x‖');
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(nearby).sort());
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
