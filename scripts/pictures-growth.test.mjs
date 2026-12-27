// node --test scripts/     The pictures about a spin that grows without end in a smooth flow: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { curl } from './pictures/spin.mjs';
import { TIMES, greatest, growth, high, low, madeUp, stripesAt, thinnest, topSpeed, upward } from './pictures/growth.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(growth, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), near = (a, b, e = 1e-4) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

const flow = (t) => ([x, y]) => [Math.sin(2 * Math.PI * y), 0, upward(t)(x, y)], places = [0, 0.13, 0.25, 0.5, 0.61, 0.9];
test('the flow is that of the Lean proof, and the greatest spin is what stretch_curl gives', () => {
  assert.ok(source('HeightIndep/Test.lean').includes('!₂[Real.sin (2 * Real.pi * x 1), 0, Real.sin (2 * Real.pi * (x 0 - t * Real.sin (2 * Real.pi * x 1)))]')); assert.ok(source('HeightIndep/SpinGrows.lean').includes('theorem stretch_speed_le (t : ℝ) (x : Space 3) : ‖stretch x t‖ ≤ 2'));
  for (const t of TIMES) { near(Math.hypot(...curl(flow(t), [0, 0, 0])), greatest(t), 1e-2); for (const x of places) for (const y of places) assert.ok(Math.hypot(...curl(flow(t), [x, y, 0])) <= greatest(t) + 1e-2); }
  for (const t of [0, 0.1, 1, 7, 100]) { assert.ok(low(t) <= greatest(t) && greatest(t) <= high(t)); near(topSpeed(t), Math.SQRT2, 0.02); assert.ok(topSpeed(t) <= 2); }
});
test('the stripes are the places where the fluid moves up, and their thinnest width is right', () => {
  for (const t of TIMES) {
    const all = stripesAt(t); for (const y of [0, 0.1, 0.4, 0.75]) for (const x of places.slice(1)) { const v = upward(t)(x, y); if (Math.abs(v) < 1e-6) continue; assert.equal(all.some((s) => s.some(([l, r, h]) => Math.abs(h - y) < 1e-9 && l < x && x < r)), v > 0, `${t}: ${x}, ${y}`); }
    // Across the stripe at the place 0: half a period of the pattern along its steepest direction.
    const e = 1e-5, g = [(upward(t)(e, 0) - upward(t)(-e, 0)) / (2 * e), (upward(t)(0, e) - upward(t)(0, -e)) / (2 * e)]; near(thinnest(t), Math.PI / Math.hypot(...g), 1e-4);
  }
});
test('the sketch is infinite at the time 1, and it says that it is a sketch', () => { assert.equal(madeUp(1), Infinity); assert.ok(madeUp(0.999) > 900); const { svg } = of('growths'); assert.match(svg, />only a sketch</); assert.match(svg, /made-up curve and not our flow/); });
test('another claim has another picture, or none', () => {
  no('between', '(∃ x, 4 *', '(∀ x, 4 *'); no('between', '(t + 1)', '(t + 2)'); no('thinner', 'Periodic 0 u₀', 'Periodic nu u₀'); no('growths', '∀ t ≥ 0', '∀ t > 0'); no('speeds', '∃ (u₀', '∀ (u₀');
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(growth).sort());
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
