// node --test scripts/     The pictures about points with whole-number distances: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { FURTHER, SPREAD, TRIANGLE, between8, distances, eight, most, wholeDistance } from './pictures/distances.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(distances, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

test('a distance counts as whole only if its square is a square', () => {
  assert.equal(wholeDistance([0, 0], [3, 4]), 5); assert.equal(wholeDistance([1, 1], [1, 1]), 0); assert.equal(wholeDistance([0, 0], [1, 1]), undefined); assert.equal(wholeDistance([0, 0], [1000000, 1]), undefined, 'no rounding');
});
test('the eight points are on one circle, all 28 distances are whole, and they are on no line', () => {
  assert.equal(new Set(eight.map(String)).size, 8); for (const [x, y] of eight) { assert.ok(Number.isSafeInteger(x) && Number.isSafeInteger(y)); assert.equal(x * x + y * y, 15625 ** 2); }
  const all = eight.flatMap((p, i) => eight.slice(i + 1).map((q) => between8(p, q))); assert.equal(all.length, 28); for (const d of all) assert.ok(Number.isInteger(d) && d > 0 && d <= 125);
  // 15625 in the lists is the radius 62.5 on the card, so 250 times as large; the largest distance is the diameter.
  assert.equal(15625 / 250, 62.5); assert.equal(Math.max(...all), 125); const [a, b, c] = eight; assert.notEqual((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]), 0);
  assert.deepEqual(eight.slice(1).map((q) => between8(eight[0], q)).sort((x, y) => x - y), [35, 44, 75, 100, 117, 120, 125]);
  for (const d of [35, 44, 75, 100, 117, 120, 125]) assert.ok(of('eightpoints').svg.includes(`>${d}</text>`), String(d));
});
test('the triangle and the bound are those of the Lean tests, and the bound holds', () => {
  const s = source('Anning/Test.lean'); assert.ok(s.includes('{!₂[0, 0], !₂[3, 0], !₂[0, 4]}')); assert.ok(s.includes('S.encard ≤ 126')); assert.equal(most(3, 4), 126); assert.ok(source('Anning/Bound.lean').includes('S.encard ≤ (2 * (2 * a + 1) * (2 * b + 1) : ℕ)')); assert.ok(of('anchors').svg.includes('126'));
  // All points of the square paper with whole distances to the three corners: their differences stay within the bounds, and at most two share a pair.
  const pairs = {}; let n = 0; for (let x = -60; x <= 60; x++) for (let y = -60; y <= 60; y++) { const r = TRIANGLE.map((p) => wholeDistance(p, [x, y])); if (r.includes(undefined)) continue; n++; assert.ok(Math.abs(r[0] - r[1]) <= 3 && Math.abs(r[0] - r[2]) <= 4); const k = `${r[0] - r[1]},${r[0] - r[2]}`; pairs[k] = (pairs[k] ?? 0) + 1; }
  assert.ok(n >= 4 && n <= 126); assert.ok(Math.max(...Object.values(pairs)) <= 2); assert.deepEqual(TRIANGLE.map((p) => wholeDistance(p, FURTHER)), [5, 4, 3]);
});
test('the set inside the line has whole places', () => { assert.deepEqual(SPREAD, [0, 1, 3, 6, 10, 15]); assert.ok(of('onlysome').svg.includes('0, 1, 3, 6, 10, 15')); });
test('another claim has another picture, or none', () => {
  no('coordinates', '(S : Set (EuclideanSpace ℝ (Fin 2)))', '(S : Set (EuclideanSpace ℝ (Fin 3)))'); no('wholepoints', 'S.Infinite', 'S.Finite'); no('everypair', '∀ q ∈ S', '∃ q ∈ S'); no('wholeornot', 'n : ℤ', 'n : ℚ'); no('throughtwo', 'a ≠ b', 'a = b'); no('onlysome', 'S ⊆', 'S ='); no('eightpoints', 'S.Infinite', 'S.Nonempty'); no('anchors', 'n : ℤ', 'n : ℚ');
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(distances).sort());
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
