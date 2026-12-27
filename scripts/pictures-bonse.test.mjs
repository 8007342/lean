// node --test scripts/     The pictures about the number 30 and Bonse's inequality: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { KINDS, LIMIT, ROWS, gcd, lastOfKind, left, nth, ofTheKind, product } from './pictures/bonse.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(lastOfKind, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), near = (a, b, e = 1e-4) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

const isPrime = (m) => m > 1 && !Array.from({ length: m - 2 }, (_, i) => i + 2).some((d) => m % d === 0), share = (a, b) => Array.from({ length: Math.min(a, b) }, (_, i) => i + 1).filter((d) => d > 1 && a % d === 0 && b % d === 0).length > 0;
const boxes = (svg, cls) => [...svg.matchAll(new RegExp(`class="${cls}"[^>]*/><text[^>]*>(\\d+)<`, 'g'))].map((m) => +m[1]);
test('the numbers that are left for 30 and 60 are those of the Lean tests, counted in another way too', () => {
  const s = source('Bonse/Test.lean'); for (const part of ['{7, 11, 13, 17, 19, 23, 29}', '49 < 60 ∧ Nat.Coprime 49 60 ∧ ¬ Nat.Prime 49', '{1, 2, 3, 4, 6, 8, 12, 18, 24, 30}', 'P 3 ^ 2 = 49 ∧ ∏ i ∈ Finset.range 3, P i = 30', 'P 5 ^ 2 = 169 ∧ ∏ i ∈ Finset.range 5, P i = 2310']) assert.ok(s.includes(part), part);
  for (let n = 1; n < 90; n++) assert.deepEqual(left(n), Array.from({ length: n }, (_, i) => i).filter((m) => m > 1 && !share(m, n)), `${n}`); assert.equal(gcd(49, 60), 1);
  assert.deepEqual(left(30), [7, 11, 13, 17, 19, 23, 29]); assert.deepEqual(boxes(of('thirty').svg, 'hit'), left(30)); assert.deepEqual(boxes(of('thirty').svg, 'bad'), []); assert.deepEqual(boxes(of('sixty').svg, 'bad'), [49]); assert.deepEqual(boxes(of('sixty').svg, 'hit'), left(60).filter((m) => m !== 49));
  for (const [t, n] of [['thirty', 30], ['sixty', 60]]) assert.equal(of(t).svg.match(/<path class="line" d="([^"]*)"/)[1].split('M').length - 1, n - 1 - left(n).length, t); // 1 is not crossed out
});
test('ten numbers have the property', () => { assert.equal(LIMIT, 1000); assert.deepEqual(KINDS, [1, 2, 3, 4, 6, 8, 12, 18, 24, 30]); for (let n = 1; n <= 200; n++) assert.equal(ofTheKind(n), left(n).every(isPrime)); assert.deepEqual(boxes(of('tenkind').svg, 'hit'), KINDS); assert.ok(!ofTheKind(10) && left(10).includes(9)); });
test('the primes are counted from 0, and the product wins from n = 4 on', () => {
  assert.deepEqual([0, 1, 2, 3, 4, 5].map(nth), [2, 3, 5, 7, 11, 13]); assert.deepEqual(ROWS.map((n) => [product(n), nth(n) ** 2]), [[2, 9], [6, 25], [30, 49], [210, 121], [2310, 169]]); for (let n = 1; n < 12; n++) assert.equal(nth(n) ** 2 < product(n), n >= 4);
  const wide = [...of('race').svg.matchAll(/class="(?:in|hit)" x="50" y="\d+" width="([\d.]+)" height="14"/g)].map((m) => +m[1]), all = ROWS.flatMap((n) => [product(n), nth(n) ** 2]); assert.equal(wide.length, 10); wide.forEach((w, i) => near(w, 64 * Math.log10(all[i]), 0.06));
});
test('another claim has another picture, or none', () => { no('thirty', 'm < 30', 'm < 60'); no('sixty', '1 < m', '0 < m'); no('tenkind', 'n ≤ 30', 'n ≤ 60'); no('fromzero', 'range n', 'range (n + 1)'); no('race', '4 ≤ n', '3 ≤ n'); });
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(lastOfKind).sort());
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
