// node --test scripts/     The pictures about the values of a polynomial: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { AT, EULER, FROM, ODD, START, TWO, divisor, polynomial, prime, value } from './pictures/polynomial.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(polynomial, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), near = (a, b, e = 1e-4) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

const primes = (n) => { const no = new Set(); for (let p = 2; p * p <= n; p++) for (let m = p * p; m <= n; m += p) no.add(m); return Array.from({ length: n - 1 }, (_, i) => i + 2).filter((m) => !no.has(m)); };
test('primes and divisors are right, against a sieve', () => { assert.deepEqual(Array.from({ length: 2001 }, (_, i) => i).filter(prime), primes(2000)); for (let m = 2; m < 500; m++) assert.equal(m % divisor(m), 0); });
test('Euler’s polynomial gives forty primes and then 41 · 41, as in the Lean tests', () => {
  const s = source('PrimePoly/Test.lean'); for (const part of ['∀ n < 40, Nat.Prime (n ^ 2 + n + 41)', '40 ^ 2 + 40 + 41 = 41 * 41', '| 0 => 41 | 1 => 1 | 2 => 1', 'if i = 0 then 2 else 0']) assert.ok(s.includes(part), part);
  assert.equal(START, 40); const all = new Set(primes(2000)); for (let n = 0; n < 40; n++) { assert.equal(value(EULER, n), n * n + n + 41); assert.ok(all.has(n * n + n + 41)); assert.ok(of('forty').svg.includes(`>${n * n + n + 41}<`)); } assert.equal(value(EULER, 40), 41 * 41); assert.ok(of('forty').svg.includes('1681 = 41 · 41'));
});
test('the small sum, the constant and the odd numbers are computed from the sum of the statement', () => {
  assert.equal(value(EULER, AT), 41 + 3 + 9); assert.ok(of('spelled').svg.includes('41 + 3 + 9 = 53')); for (let n = 0; n < 20; n++) { assert.equal(value(TWO, n), 2); assert.equal(value(ODD, n), 2 * n + 1); }
  assert.ok(prime(value(ODD, FROM)) && prime(value(ODD, FROM + 1)) && !prime(value(ODD, FROM + 2))); assert.ok(of('odds').svg.includes('21 = 3 · 7'));
});
test('in steps of 41² each value is 41 times a number that leaves the rest 1', () => { for (let k = 1; k < 9; k++) { const m = value(EULER, 1681 * k); assert.equal(m % 41, 0); assert.equal((m / 41) % 41, 1); assert.ok(m / 41 > 1); } assert.ok(of('echo').svg.includes(value(EULER, 1681).toLocaleString('en-US'))); });
test('another claim has another picture, or none', () => { no('spelled', 'range (d + 1)', 'range d'); no('constanttwo', 'a d ≠ 0', 'a 0 ≠ 0'); no('odds', '∃ n ≥ N', '∀ n ≥ N'); no('echo', '1 < |c|', '0 < |c|'); no('forty', '∃ n ≥ N', '∃ n ≤ N'); });
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(polynomial).sort());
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
