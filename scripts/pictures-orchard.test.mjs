// node --test scripts/     The pictures about hidden trees in an orchard: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { FOUR, HIGH, NEAREST, TREE, WIDE, WRONG, gcd, hiddenTree, hiding, square, trees } from './pictures/orchard.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(trees, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

test('a tree is hidden, in the words of the statement, exactly if a number above 1 divides both its numbers', () => {
  for (let x = 1; x <= 30; x++) for (let y = 1; y <= 30; y++) { const all = hiding([x, y]); assert.equal(all.length > 0, hiddenTree([x, y]), `${x}, ${y}`); for (const [a, b] of all) assert.ok(a > 0 && a < x && b > 0 && b < y && a * y === b * x); }
  assert.deepEqual(hiding(TREE)[0], [2, 3]); assert.notEqual(WRONG[0] * TREE[1], WRONG[1] * TREE[0]);
});
test('the four hiding trees are those of the statement and of the Lean test', () => {
  const s = source('Orchard/Test.lean'), t = source('Statements/HiddenOrchardSquares.lean'); assert.ok(s.includes('BlockedFromOrigin (14 + i) (20 + j)')); for (const [a, b] of FOUR) { assert.ok(s.includes(`exact ⟨${a}, ${b}, by omega`)); assert.ok(t.includes(`(${a}, ${b})`)); }
  square(NEAREST[2], 2).forEach((p, i) => assert.ok(hiding(p).some((h) => String(h) === String(FOUR[i])))); assert.equal(2 * 21, 3 * 14);
});
test('no hidden square of 2 or of 3 trees along each side is nearer', () => {
  for (const k of [2, 3]) { const [p, q] = NEAREST[k], far = p * p + q * q, found = []; for (let x = 1; x * x <= far; x++) for (let y = x; x * x + y * y <= far; y++) if (gcd(x, y) > 1 && square([x, y], k).every(hiddenTree)) found.push([x, y]); assert.deepEqual(found, [NEAREST[k]], `k = ${k}`); }
  const { svg } = of('nine'); assert.match(svg, /found this by computer, and have not proved it in Lean/); for (const t of square(NEAREST[3], 3)) assert.ok(t.every((v) => v % gcd(...t) === 0) && svg.includes(`>${gcd(...t)}</text>`));
});
test('the orchard shows each tree once, full if it can be seen', () => { const { svg } = of('orchard'), n = square([1, 1], 11).filter(([x, y]) => x <= WIDE && y <= HIGH).filter(hiddenTree).length; assert.equal(svg.match(/<circle class="pt"/g).length, n + 1, 'the hidden trees and the eye'); assert.equal(svg.match(/<g class="dot">/g).length, WIDE * HIGH - n + 1); assert.ok(svg.includes(`Here ${n} of ${WIDE * HIGH} trees are hidden`)); });
test('another claim has another picture, or none', () => {
  no('sizes', '(k : ℕ)', '(k : ℤ)'); no('orchard', '∃ x y', '∀ x y'); no('places', '∀ i < k', '∀ i ≤ k'); no('nearer', 'a < x + i', 'a ≤ x + i'); no('crossways', 'a * (y + j) = b * (x + i)', 'a * (x + i) = b * (y + j)'); no('foursights', '0 < b ∧', ''); no('nine', '= b * (x + i)', '< b * (x + i)');
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(trees).sort());
  for (const { id, n, p, svg } of drawn) {
    const where = `${id}, card ${n}, ${p.type}`, [, w, h] = svg.match(/viewBox="0 0 (\S+) (\S+)"/).map(Number); assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /not in this Lean/, where); assert.doesNotMatch(svg, /NaN|undefined|Infinity/, where);
    for (const s of svg.match(/<figcaption>([\s\S]*)<\/figcaption>/)[1].split(/(?<=[.?!])\s+/)) assert.ok(s.split(/\s+/).length <= 25, `${where}: ${s}`);
    for (const [, d] of svg.matchAll(/ d="([^"]+)"/g)) for (const [, x, y] of d.matchAll(/[ML](-?[\d.]+) (-?[\d.]+)/g)) assert.ok(+x >= 0 && +x <= w && +y >= 0 && +y <= h, `${where}: a line at ${x}, ${y}`);
    for (const [, x, y, a, b] of svg.matchAll(/<rect class="[^"]*" x="([^"]+)" y="([^"]+)" width="([^"]+)" height="([^"]+)"/g)) assert.ok(+x >= 0 && +x + +a <= w && +y >= 0 && +y + +b <= h, `${where}: a box at ${x}, ${y}`);
    for (const [, x, y, anchor, cls, s] of svg.matchAll(/<text x="([^"]+)" y="([^"]+)" text-anchor="(\w+)"(?: class="(\w+)")?>([^<]*)</g)) {
      const l = s.length * (cls === 'num' ? 7.4 : 6.8), from = anchor === 'start' ? +x : anchor === 'end' ? +x - l : +x - l / 2; assert.ok(from >= -1 && from + l <= w + 1 && +y >= 10 && +y <= h - 2, `${where}: “${s}” does not fit`);
    }
  }
});
