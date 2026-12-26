// node --test scripts/     The cards of Human Needed: their data, their checks, and the pages as generated.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import vm from 'node:vm';
import { LEVELS, bare, cardData, checkCards, common, find, longest, markLean, markMath, unasked } from './human-cards.mjs';
import { FUNCTIONS, cardPicture, factors, interval, LAWS, lawAt, primesTo } from './human-pictures.mjs';
import { guide, lean, signsIn, warning, TEMPLATE, FIELDS } from './site-review.mjs';
import { ROOT, contrast, esc, read } from './site-lib.mjs';

const g = guide(), shared = common(), with3 = g.theorems.filter((t) => cardData(t.id));
const ID = 'erdos-889-v0-gt-1', T = g.theorems.find((t) => t.id === ID);
const facts = (t = T, more = {}) => ({ id: t.id, code: lean(t.id), pieces: t.lines.map(([c]) => c), readings: g.definitions, ...more });
const main = (path) => read(`site/human-needed/${path}index.html`).match(/<main[\s\S]*<\/main>/)[0];
const text = (html) => html.replace(/<mark class="m-.">(<b>.<\/b>)?/g, '').replace(/<[^>]+>/g, '').replace(/&quot;/g, '"').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&#(\d+);/g, (_, n) => String.fromCharCode(n)).replace(/&#x(\w+);/g, (_, n) => String.fromCharCode(parseInt(n, 16))).replace(/&amp;/g, '&');
const page = (t, n) => main(`${t.id}/answer/${n > 1 ? `${n}/` : ''}`);
const every = with3.flatMap((t) => checkCards(cardData(t.id), facts(t)).map((c) => ({ t, c, m: page(t, c.n) })));

// ---- the data ------------------------------------------------------------------------------------------
test('broken data stops the build, and the message says where and what', () => {
  const broken = (change, more) => { const d = cardData(ID); change?.(d); return () => checkCards(d, facts(T, more)); };
  assert.equal(broken()().length, 8);
  const cases = [
    ['a mark that is not in the Lean', (d) => { d.cards[1].lean.mark.a = 'range (k + 1)'; }, /erdos-889-v0-gt-1\.json: card 2 \(The earlier numbers\): “range \(k \+ 1\)” is not in the Lean/],
    ['a mark that occurs twice', (d) => { d.cards[3].lean.mark.b = 'ℕ∞'; }, /card 4 .*“ℕ∞” occurs 2 times in the Lean/],
    ['other letters on the two sides', (d) => { d.cards[0].math = d.cards[0].math.replace('[[b|', '[[c|'); }, /card 1 .*marks a, c, the Lean has a, b/],
    ['marks that overlap', (d) => { d.cards[2].lean.mark.a = 'range k, ¬ p'; }, /card 3 .*overlap/],
    ['a line of the statement on no card', (d) => { for (const c of d.cards) if (c.lean.from === 'statement') { delete c.lean.mark; c.kind = 'whole'; c.math = bare(c.math); } }, /nothing is marked on any card in this part of the statement: ∀ n : ℕ,/],
    ['a hypothesis on no card, though its line is', (d) => { for (const c of [d.cards[4], d.cards[6]]) { delete c.lean.mark.b; c.lean.mark.a = '∀ n : ℕ'; c.math = '[[a|x]]'; } }, /in this part of the statement: n ∉ \(\{0, 1, 2, 3, 4, 7, 8, 16\} : Finset ℕ\) →/],
    ['a line of a definition on no card', (d) => { d.cards.splice(1, 2); delete d.cards[0].lean.mark.b; d.cards[0].math = '[[a|x]]'; }, /in this part of the definition v: ∀ i ∈ range k, ¬ p ∣ n \+ i\)\)\.card/],
    ['a definition on no card', (d) => { d.cards.splice(3, 1); }, /the definition v₀ is on no card/],
    ['a definition that does not exist', (d) => { d.cards[0].lean.from = 'w'; }, /card 1 .*there is no definition “w” in this statement, only statement, v, v₀/],
    ['a definition without a reading', null, /the definition v has no reading: add “Erdos889:v”/, { readings: { 'Erdos889:v₀': 'x' } }],
    ['a long sentence', (d) => { d.cards[0].explain = 'word '.repeat(26); }, /card 1 .*a sentence of 26 words, and 25 is the most/],
    ['no question', (d) => { d.cards[0].ask = 'Look at $n$'; }, /card 1 .*"ask" must end in a question mark/],
    ['an unknown warning', (d) => { d.cards[0].miss[0].common = 'xy'; }, /card 1 .*there is no warning “xy”/],
    ['a warning that does not say what happens here', (d) => { delete d.cards[0].miss[0].here; }, /needs "here"/],
    ['a warning about words that are not there', (d) => { d.cards[0].miss[0].words = '1 / 0'; }, /“1 \/ 0” is not in the Lean/],
    ['an unknown level', (d) => { d.cards[0].miss[0].level = 'red'; }, /"level" is red, not one of easy, changes/],
    ['three warnings', (d) => { d.cards[0].miss = Array(3).fill(d.cards[0].miss[0]); }, /3 warnings, and 2 is the most/],
    ['a picture without its numbers', (d) => { delete d.cards[1].picture.k; }, /card 2 .*the picture “range” needs k/],
  ];
  for (const [name, change, message, more] of cases) assert.throws(broken(change, more), message, name);
  assert.throws(broken((d) => { d.cards[0].ask = ''; d.cards[1].title = ''; }), (e) => /card 1/.test(e.message) && /card 2/.test(e.message), 'all that is wrong is said at once');
  const own = broken((d) => { d.cards[0].miss = [{ level: 'changes', words: '.card', text: 'A trap.', here: 'It bites.' }]; })()[0].miss[0];
  assert.match(warning(own), /class="miss changes"><p><strong>This changes the meaning:<\/strong> <code>\.card<\/code>/);
});
test('sentences are counted without formulas, and pieces found across line breaks', () => {
  assert.equal(longest('One $a + b + c$ two. Three `x y z`!').length, 3); assert.equal(bare('a [[b|c $d$]] e'), 'a c X e');
  assert.deepEqual(find('ab\n   cd', 'b cd'), [1, 8]); assert.deepEqual(find('x : N := N', ': [[N]] :='), [4, 5]);
});
test('marks keep the Lean and its colours', () => {
  const html = '<pre class="shiki"><code><span class="h1">ab</span> &#x3C; cd\n  ef</code></pre>';
  assert.equal(markLean(html, 'ab < cd\n  ef', [[1, 12, 'a']]), '<pre class="shiki"><code><span class="h1">a<mark class="m-a"><b>a</b>b</mark></span><mark class="m-a"> &#x3C; cd</mark>\n  <mark class="m-a">ef</mark></code></pre>');
  assert.throws(() => markLean(html, 'ab', []), /not the Lean/);
  assert.equal(markMath('x [[a|y]].', esc), 'x <mark class="m-a"><b>a</b>&#8288;y</mark>.');
});

// ---- the pictures --------------------------------------------------------------------------------------
test('the numbers in the pictures are those of the definitions', () => {
  const divides = (p, m) => m % p === 0, prime = (p) => p > 1 && !Array.from({ length: p }, (_, d) => d).some((d) => d > 1 && divides(d, p));
  const v = (n, k) => Array.from({ length: n + k + 1 }, (_, p) => p).filter((p) => prime(p) && divides(p, n + k) && !Array.from({ length: k }, (_, i) => n + i).some((m) => divides(p, m))).length;
  const f = FUNCTIONS.newPrimes, eight = [0, 1, 2, 3, 4, 7, 8, 16];
  assert.deepEqual(factors(20), [2, 2, 5]);
  for (let n = 1; n <= 30; n++) {
    let most = 0;
    for (let k = 0; k <= 40; k++) { assert.equal(f.at(n, k), v(n, k), `v(${n}, ${k})`); most = Math.max(most, f.at(n, k)); }
    assert.equal(f.sup(n), most, `v₀(${n})`); assert.equal(f.sup(n) > 1, !eight.includes(n), `${n}: what the cards say about the eight`);
  }
});
test('a picture says in words what it shows, and refuses what it cannot show', () => {
  assert.match(cardPicture({ type: 'range', n: 17, k: 3 }, ''), /range 3 holds 0, 1 and 2\. So n \+ i is 17, 18 or 19\. The number n \+ k = 20/);
  assert.match(cardPicture({ type: 'divides', n: 17, k: 3 }, ''), /2 also divides 18, so it is dropped\. 5 divides none of 17, 18 and 19, so it is kept\. So v\(17, 3\) = 1\./);
  assert.equal(cardPicture(undefined, ''), '');
  for (const [p, m] of [[{ type: 'xy' }, /no picture “xy”/], [{ type: 'sup', f: 'xy', name: 'v', n: 1, to: 2 }, /no function “xy”/], [{ type: 'outside', to: 20 }, /needs a set/]]) assert.throws(() => cardPicture(p, ''), m);
  assert.throws(() => cardPicture({ type: 'bound', f: 'newPrimes', name: 'v₀', from: 16, to: 20 }, '1 < v₀ n'), /not more than 1/);
  for (const { c, m } of every) if (c.picture) assert.match(m, /<svg viewBox="[^"]+" role="img" aria-label="[^"]{20,}">[\s\S]*?<figcaption>[^<]{20,}</, `card ${c.n}`); else assert.ok(c.kind === 'source' || c.noPicture?.length > 20, `card ${c.n}: add a "picture", or say in "noPicture" why none would help`);
});

// Every kind of end: in, out, computed from x, both ends the same, and nothing at all.
const INTERVALS = [[{ set: 'Ioc', from: 0, to: 4 }, [1, 2, 3, 4]], [{ set: 'Icc', from: 2, to: 5 }, [2, 3, 4, 5]], [{ set: 'Ioc', from: 0, x: 10.5 }, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], [{ set: 'Ioc', from: 0, x: 7 }, [1, 2, 3, 4, 5, 6, 7]],
  [{ set: 'Ioc', from: 0, x: 0.5 }, []], [{ set: 'Icc', from: 3, to: 3 }, [3]], [{ set: 'Ioc', from: 3, to: 3 }, []], [{ set: 'Icc', from: 4, to: 2 }, []]];
test('the interval shows which ends are in, and is about the Lean of its card', () => {
  const L = '∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, f p', pic = (p, lean = L) => cardPicture({ type: 'interval', ...p }, lean), dots = (s) => s.split('class="dot"').length - 1;
  for (const [p, want] of INTERVALS) { assert.deepEqual(interval(p).all, want); assert.equal(dots(pic(p, `Finset.${p.set} a ⌊x⌋₊`)), want.length, JSON.stringify(p)); }
  const m = pic({ set: 'Ioc', from: 0, x: 10.5, only: 'prime' });
  assert.match(m, /<figcaption>For x = 10\.5 the upper end is <code>⌊10\.5⌋₊<\/code> = 10\. <code>Ioc 0 10<\/code>: 0 is out, 10 is in, and 11 is out\. It holds every number from 1 to 10\. Full dots: the primes in it, 2, 3, 5 and 7\.</);
  assert.equal(dots(m), 4); assert.match(pic({ set: 'Icc', from: 2, to: 5 }, 'Icc a b'), /Icc 2 5: 2 is in, 5 is in, and 6 is out\. Full dots: the numbers in it, 2, 3, 4 and 5\./);
  assert.match(pic({ set: 'Ioc', from: 0, x: 0.5 }), /Ioc 0 0: 0 is out, and 1 is out\. Full dots: none, because it has no numbers\./); assert.match(pic({ set: 'Icc', from: 4, to: 2 }, 'Icc a b'), /below 4, so it holds no number/);
  for (const [p, why, lean] of [[{ from: 0, x: 5 }, /needs set/], [{ set: 'Ico', from: 0, x: 5 }, /not Ioc or Icc/], [{ set: 'Ioc', from: 0 }, /either "to".*or "x"/], [{ set: 'Ioc', from: 0, to: 3, x: 3 }, /either "to"/], [{ set: 'Ioc', from: -1, to: 3 }, /"from" must/],
    [{ set: 'Ioc', from: 0, to: 2.5 }, /"to" must/], [{ set: 'Ioc', from: 0, x: -2 }, /not negative/], [{ set: 'Ioc', from: 0, x: '5' }, /must be a number/], [{ set: 'Ioc', from: 0, x: 40 }, /42 numbers, and 16 is the most/], [{ set: 'Ioc', from: 1, x: 5 }, /the Lean has Ioc 0/],
    [{ set: 'Icc', from: 0, x: 5 }, /no Finset\.Icc in this Lean/], [{ set: 'Ioc', from: 0, to: 5 }, /no Finset\.Ioc/, 'x ∈ Set.Ioc 0 1'], [{ set: 'Ioc', from: 0, x: 5 }, /no ⌊…⌋₊/, 'Finset.Ioc 0 n'], [{ set: 'Ioc', from: 0, to: 5, only: 'prime' }, /no \.Prime/, 'Finset.Ioc 0 n'], [{ set: 'Ioc', from: 0, to: 5, only: 'odd' }, /"only" is odd/]])
    assert.throws(() => pic(p, lean), why, JSON.stringify(p));
});
// The laws, computed a second time in another way: prime by trial division, the sums one number after the other.
const slowPrimes = (x) => Array.from({ length: Math.floor(x) + 1 }, (_, i) => i).filter((m) => m > 1 && !Array.from({ length: m }, (_, d) => d).some((d) => d > 1 && m % d === 0));
test('what the pictures of sums, products and first primes compute is right', () => {
  assert.deepEqual(primesTo(500), slowPrimes(500)); assert.deepEqual(primesTo(1.9), []); assert.equal(primesTo(1e5).length, 9592);
  const close = (a, b, e = 1e-9) => assert.ok(Math.abs(a - b) < e, `${a} and ${b}`), M = 0.2614972128;
  for (const x of [2, 3, 7, 10.5, 100, 500]) {
    let [one, two, three] = [0, 0, 1]; for (const p of slowPrimes(x)) { one += Math.log(p) / p; two += 1 / p; three -= three / p; }
    close(lawAt('mertensFirst', x), one - Math.log(x)); close(lawAt('mertensSecond', x), two - Math.log(Math.log(x)) - M, 1e-6); close(lawAt('mertensThird', x), three * Math.log(x));
  }
  for (let n = 0; n < 60; n++) assert.equal(lawAt('nextPrime', n), slowPrimes(100).find((p) => p >= n));
  close(LAWS.mertensThird.limit, 0.5614594836);
});
const FIRST = '|∑ p ∈ S, Real.log p / p - Real.log x| ≤ C', SECOND = '|∑ p ∈ S, 1 / (p : ℝ) - Real.log (Real.log x) - M| ≤ C', THIRD = '∏ p ∈ S, (1 - 1 / (p : ℝ))', NEXT = '∃ p, n ≤ p ∧ p.Prime';
test('a line shows which numbers are meant, and leaves out what the Lean leaves out', () => {
  const pic = (p, lean) => cardPicture({ type: 'line', ...p }, lean), full = (s) => [...s.matchAll(/class="dot">.*?<text[^>]*>([^<]*)/g)].map((x) => x[1]);
  assert.deepEqual(full(pic({ set: 'ℤ', to: 2 }, '{x : ℤ}')), ['−2', '−1', '0', '1', '2']); assert.deepEqual(full(pic({ set: 'ℤ', to: 2, without: 0 }, '{x : ℤ} (hx : x ≠ 0)')), ['−2', '−1', '1', '2']);
  assert.deepEqual(full(pic({ set: 'ℕ', to: 3 }, '(n : ℕ)')), ['0', '1', '2', '3']); assert.deepEqual(full(pic({ set: 'ℕ', to: 14, atLeast: 7, only: 'prime' }, `(n : ℕ) : ${NEXT}`)), ['7', '11', '13']);
  assert.match(pic({ set: 'ℝ', above: 0 }, '∃ c : ℝ, 0 < c ∧'), /c may be any real number on the thick line.*0 itself is left out/);
  for (const [p, lean, why] of [[{ set: 'ℚ' }, '(x : ℚ)', /not ℕ, ℤ, ℝ or ℝ≥0∞/], [{ set: 'ℤ', to: 3 }, '(n : ℕ)', /nothing in this Lean is of the kind ℤ/], [{ set: 'ℕ', to: 3 }, '(n : ℕ∞)', /kind ℕ/], [{ set: 'ℕ' }, '(n : ℕ)', /needs "to"/], [{ set: 'ℤ', to: 3, without: 0 }, '(x : ℤ)', /“≠ 0” is not/], [{ set: 'ℤ', to: 8 }, '(x : ℤ)', /17 numbers/],
    [{ set: 'ℕ', to: 9, atLeast: 3 }, '(n : ℕ)', /"atLeast"/], [{ set: 'ℕ', to: 9, only: 'prime' }, '(n : ℕ)', /\.Prime/], [{ set: 'ℕ', to: 10, atLeast: 8, only: 'prime' }, `(n : ℕ) : ${NEXT}`, /no number is left/], [{ set: 'ℝ', above: 1 }, '∃ c : ℝ, 0 < c', /“a < …”/], [{ set: 'ℝ' }, '∃ c : ℝ, 0 < c', /“a < …”/]]) assert.throws(() => pic(p, lean), why, JSON.stringify(p));
});
test('sums, products and their limits: right in words, and only for the Lean that they are about', () => {
  assert.match(cardPicture({ type: 'series', f: 'mertensFirst', x: 7 }, FIRST), /aria-label="\(log p\)\/p for the primes up to 7: 0\.347 for 2, 0\.366 for 3, 0\.322 for 5, 0\.278 for 7\./);
  assert.match(cardPicture({ type: 'series', f: 'mertensFirst', x: 3, minus: true }, FIRST), /0\.713.*1\.099, is taken away from it once\. −0\.386 remains, a negative number/);
  assert.match(cardPicture({ type: 'series', f: 'mertensSecond', x: 7, minus: true }, SECOND), /1\.176 − 0\.927 = 0\.249.*The theorem only says that some M exists/s);
  assert.match(cardPicture({ type: 'series', f: 'mertensThird', x: 5 }, THIRD), /1\/2 times 2\/3 times 4\/5 is 4\/15\..*about 0\.267/s);
  assert.match(cardPicture({ type: 'points', f: 'mertensThird', at: [2, 5, 100] }, THIRD), /2: 0\.347, 5: 0\.429, 100: 0\.554\. The line is at 0\.561/);
  assert.match(cardPicture({ type: 'points', f: 'nextPrime', at: [0, 7, 8, 14] }, NEXT), /0: 2, 7: 7, 8: 11, 14: 17\./);
  const m = cardPicture({ type: 'points', f: 'mertensSecond', at: [2, 10, 1000], C: 1 }, SECOND), high = [...m.matchAll(/<rect class="in"[^>]* height="([\d.]+)"/g)].map((x) => Number(x[1]));
  assert.ok(high[0] > high[1] && high[1] > high[2]); assert.ok(Math.abs(high[0] / high[1] - Math.log(10) / Math.log(2)) < 0.02, 'the boxes are as high as C / log x');
  const s = (p) => ({ type: 'series', ...p }), q = (p) => ({ type: 'points', at: [2, 3, 5], ...p });
  for (const [p, lean, why] of [[s({ f: 'xy', x: 5 }), '', /no law “xy”/], [s({ f: 'mertensFirst', x: 5 }), SECOND, /not in this Lean/], [s({ f: 'mertensFirst', x: 1.5 }), FIRST, /0 primes/], [s({ f: 'mertensFirst', x: 50 }), FIRST, /15 primes/], [s({ f: 'mertensSecond', x: 2, minus: true }), SECOND, /not positive/], [s({ f: 'mertensSecond', x: 10, minus: true }), SECOND, /do not add up/],
    [s({ f: 'mertensThird', x: 5, minus: true }), THIRD, /nothing is taken away/], [s({ f: 'nextPrime', x: 5 }), NEXT, /not a sum or a product/], [q({ f: 'mertensFirst' }), FIRST, /needs "C"/], [q({ f: 'mertensFirst', C: 0.1 }), FIRST, /C = 0\.1 is too small/], [q({ f: 'mertensThird', C: 1 }), THIRD, /no constant C/], [q({ f: 'mertensSecond', C: 1, at: [1, 2, 3] }), SECOND, /from 2/],
    [q({ f: 'nextPrime', at: [1, 2.5, 3] }), NEXT, /whole number/], [q({ f: 'mertensFirst', C: 2, at: [3, 2, 5] }), FIRST, /that grow/], [q({ f: 'mertensFirst', C: 2, at: [2, 3, 20000] }), FIRST, /too long to write/]]) assert.throws(() => cardPicture(p, lean), why, JSON.stringify(p));
});
test('the grid of x⁴ − y⁴ is computed, and is about that Lean', () => {
  assert.match(cardPicture({ type: 'grid', to: 3 }, 'x ^ 4 - y ^ 4 ≠ z ^ 2'), /from 1 to 3: 0, -15, -80; 15, 0, -65; 80, 65, 0\./);
  assert.throws(() => cardPicture({ type: 'grid', to: 3 }, 'x ^ 4 + y ^ 4'), /not in this Lean/); assert.throws(() => cardPicture({ type: 'grid', to: 9 }, 'x ^ 4 - y ^ 4'), /2, 3 or 4/);
});
test('a condition that only the whole claim marks is named, and one with a card is not', () => {
  const claim = 'theorem t {x y : ℤ} (hx : x ≠ 0)\n    (hy : (y + 1) ≠ 0) (f : ℤ → ℤ) (ha hb : x < y) : f x = 0 -- (hz : no)', card = (kind, piece) => ({ kind, lean: { from: 'statement' }, found: [[...find(claim, piece), 'a']] });
  assert.deepEqual(unasked([card('piece', 'x ≠ 0'), card('whole', claim)], claim), ['(hy : (y + 1) ≠ 0)', '(ha hb : x < y)']);
  assert.deepEqual(unasked([card('piece', '(hx : x ≠ 0) (hy : (y + 1) ≠ 0)'), card('piece', 'x < y')], claim), []);
  for (const t of with3) assert.deepEqual(unasked(checkCards(cardData(t.id), facts(t)), lean(t.id).claim), [], t.id);
});

// ---- the pages -----------------------------------------------------------------------------------------
test('a card has everything that its question needs', () => {
  for (const { t, c, m } of every) {
    const name = `${t.id}, card ${c.n}`, boxes = [...m.matchAll(/<pre class="shiki"[^>]*>([\s\S]*?)<\/pre>/g)].map((x) => text(x[1]));
    assert.equal(boxes[0], c.text.trimEnd(), `${name}: the Lean is the Lean`);
    for (const d of [...c.uses, ...c.deeper]) assert.ok(boxes.includes(d.body.trimEnd()), `${name}: ${d.name}`);
    const need = new Set(); const look = (code, self) => { for (const d of lean(t.id).uses(code, self)) if (d.name !== c.lean.from && !need.has(d.name)) { need.add(d.name); look(d.body, d.name); } }; look(c.text, c.lean.from);
    assert.deepEqual([...c.uses, ...c.deeper].map((d) => d.name).sort(), [...need].sort(), name);
    assert.equal(new Set([...m.matchAll(/<mark class="m-(.)"><b>/g)].map((x) => x[1])).size, new Set(c.found.map((x) => x[2])).size, name);
    assert.match(m, new RegExp(`<strong>Question ${c.n} of ${c.of}</strong>`)); assert.equal(m.split('<div class="miss').length - 1, c.miss.length);
    const order = ['class="side"', 'In Lean', '<div class="miss', '<section class="ask">', 'value="Yes"'].map((x) => m.indexOf(x)).filter((x) => x > 0); assert.deepEqual(order, [...order].sort((a, b) => a - b), `${name}: warnings stand right before the question`);
    assert.doesNotMatch(m, /see above|earlier card|previous question/i);
  }
  const m = page(T, 6), i = m.indexOf('<details'); assert.ok(m.slice(0, i).includes('aria-label="The definition of v₀ in Lean"') && !m.slice(0, i).includes('aria-label="The definition of v in Lean"'), 'what the marked part uses is open, the rest is closed');
});
test('a sign is explained by its own reading, and not by that of another', () => {
  const rows = (code) => signsIn(code, { ...g, glossary: shared.signs }).rows.map(([s]) => s);
  assert.deepEqual(rows('Set.range v'), ['`Set.range v`']); assert.deepEqual(rows('range k'), ['`range k`']); assert.deepEqual(rows('Finset.range k'), ['`range k`']);
  assert.deepEqual(rows('{s : ℂ | s = 0}'), ['`{s : ℂ | …}`']); assert.deepEqual(rows('{x y : ℤ}'), ['`{x y : ℤ}`']); assert.deepEqual(rows('{s ∈ K | s = 0}'), ['`i ∈ S` and `n ∉ S`', '`{x ∈ S | …}`']);
  assert.deepEqual(rows('∫⁻ x, f x'), ['`∫⁻ x, f x`']); assert.deepEqual(rows('∫ x, f x'), ['`∫ x, f x`']); assert.deepEqual(rows('Tendsto u (𝓝[<] a) (𝓝 l)'), ['`Tendsto f A (𝓝 c)`', '`𝓝[<] a`']);
  assert.deepEqual(rows('Tendsto u atTop (𝓝 l)'), ['`Tendsto f A (𝓝 c)`', '`atTop`']); assert.deepEqual(rows('S.ncard'), ['`S.ncard`']); assert.deepEqual(rows('S.card'), ['`S.card`']);
});
test('every sign on a card is explained on it', () => {
  const all = { ...g, glossary: [...g.glossary, ...shared.signs] };
  for (const { c, m } of every) {
    const code = [c.text, ...[...c.uses, ...c.deeper].map((d) => d.body)].join('\n'), fold = m.match(/What do the signs mean\?<\/summary>([\s\S]*?)<\/details>/)[1];
    assert.equal(fold.match(/<dt>/g).length, signsIn(code, all).rows.length);
    for (const sign of code.match(/[∀∃∈∉∣¬⨆→∧∑∏∫⌊𝓝≤≠‖Δᶜ]/gu) ?? []) assert.ok([...fold.matchAll(/<dt>([\s\S]*?)<\/dt>/g)].some((x) => x[1].includes(sign)), `card ${c.n}: ${sign} has no reading: add it to "signs" in lean/human/common.json`);
  }
});
test('three equal answers, none chosen, and each leads on; without a script there is a way on too', () => {
  for (const { t, c, m } of every) {
    const next = `/human-needed/${t.id}/${c.n === c.of ? 'send/' : `answer/${c.n + 1}/`}`;
    assert.deepEqual([...m.matchAll(/<button type="button" class="btn" value="([^"]+)">/g)].map((x) => x[1]), ['Yes', 'No', 'Not sure']);
    assert.match(m, new RegExp(`<div id="card" data-js hidden data-key="[0-9a-f]{16}" data-n="${c.n}" data-next="${next}">`)); assert.ok(m.includes(`<a class="btn go" href="${next}">`));
    assert.match(m, new RegExp(`<a href="/human-needed/${t.id}/send/">Stop here and send what I have</a>`)); assert.doesNotMatch(m, /checked|aria-pressed|well done|correct!/i);
  }
});
const urlOf = (t) => new URL(main(`${t.id}/send/`).match(/href="(https:\/\/github\.com\/8007342\/lean\/issues\/new\?[^"]+)"/)[1].replace(/&amp;/g, '&'));
test('the end page has every question with a way back, and says that an answer is public before the button', () => {
  const ids = [...read(`.github/ISSUE_TEMPLATE/${TEMPLATE}`).matchAll(/^ {4}id: (\w+)$/gm)].map((x) => x[1]);
  for (const t of with3) {
    const m = main(`${t.id}/send/`), { cards } = cardData(t.id), u = urlOf(t), q = u.searchParams;
    assert.deepEqual([...m.match(/<ol class="given">[\s\S]*?<\/ol>/)[0].matchAll(/<li><a href="([^"]+)">/g)].map((x) => x[1]), cards.map((_, i) => `/human-needed/${t.id}/answer/${i ? `${i + 1}/` : ''}`));
    assert.ok(m.indexOf('<strong>What you send is public') < m.indexOf('id="github"'));
    assert.deepEqual([...q.keys()], ['template', 'title', ...FIELDS]); assert.ok(FIELDS.every((x) => ids.includes(x)));
    assert.match(q.get('commit'), /^[0-9a-f]{40}$/); assert.equal(q.get('hash').split('\n').length, lean(t.id).files.length);
    for (const c of cards) assert.ok(q.get('answers').includes(c.ask) && text(m).includes(c.ask)); assert.ok(u.href.length < 3500, `${t.id}: ${u.href.length}`); // 4,000 is the limit, with the reader's own words
  }
});
test('code on a mark, and the words of a warning, can be read: contrast 4.5, light and dark', () => {
  const own = read('site/review.css'), css = read('site/site.css'), set = (re, s) => [...s.matchAll(re)].map((m) => m[1]);
  const inks = set(/\.shiki\{(--c0[^}]*)\}/g, css).map((s) => set(/--c\d:(#\w{6})/g, s)), at = (name) => set(new RegExp(`--${name}:(#\\w{6})`, 'g'), own), ground = ['#ffffff', '#191919'], ink = ['#191919', '#efefef'];
  for (const i of [0, 1]) {
    for (const m of ['ma', 'mb', 'mc']) for (const c of [ink[i], ...inks[i]]) assert.ok(contrast(c, at(m)[i]) >= 4.5, `${c} on ${m} ${at(m)[i]}: ${contrast(c, at(m)[i]).toFixed(2)}`);
    for (const l of ['la', 'lb', 'lc', 'red']) assert.ok(contrast(at(l)[i], ground[i]) >= 4.5, l);
    assert.ok(contrast(at('la')[i], at('ma')[i]) >= 4.5, 'the word “Easy to miss” on its ground'); // the ground of a warning is paler still
    const mix = (a, b, p) => `#${[1, 3, 5].map((j) => Math.round(parseInt(a.slice(j, j + 2), 16) * p + parseInt(b.slice(j, j + 2), 16) * (1 - p)).toString(16).padStart(2, '0')).join('')}`;
    assert.ok(contrast(at('red')[i], mix(at('red')[i], ground[i], 0.08)) >= 4.5, 'the words “This changes the meaning” on their ground');
  }
  assert.deepEqual(LEVELS, { easy: 'Easy to miss', changes: 'This changes the meaning' });
});

// ---- what is said about Lean ---------------------------------------------------------------------------
test('Lean agrees with every common warning, and with the intervals above', (t) => {
  const used = new Set(with3.flatMap((x) => cardData(x.id).cards.flatMap((c) => (c.miss ?? []).map((w) => w.common))));
  for (const [id, x] of Object.entries(shared.traps)) { assert.ok(x.text && /^example\b/.test(x.example) && !/sorry|axiom/.test(x.example), id); assert.ok(used.has(id), `${id} is on no card`); }
  // The warm Lean of scripts/warm_check.lua. Where there is none, the examples are not checked, and the test says so.
  const finder = process.env.LEMMA_FINDER ?? join(process.env.CARGO_TARGET_DIR ?? join(process.env.HOME ?? '', '.cache/tillandsias-project/cargo/target'), 'release/lemma-finder');
  if (!existsSync(finder)) return t.skip('no warm Lean here: the examples were not checked');
  const ask = (code) => { const r = spawnSync(finder, ['ask'], { input: `${JSON.stringify({ v: 1, kind: 'check', timeout_s: 100, label: 'human-cards', code })}\n`, encoding: 'utf8', timeout: 120000 }); try { return JSON.parse(r.stdout); } catch { return { refused: true }; } };
  const a = ask(`import Mathlib\n${Object.values(shared.traps).map((x) => x.example).join('\n')}
${INTERVALS.map(([p, all]) => `example : Finset.${p.set} (${p.from} : ℕ) ${p.x === undefined ? p.to : `⌊(${p.x} : ℝ)⌋₊`} = {${all.join(', ')}} := by\n  ${p.x === undefined ? '' : `rw [show ⌊(${p.x} : ℝ)⌋₊ = ${interval(p).end} by rw [Nat.floor_eq_iff (by norm_num)]; norm_num]; `}decide`).join('\n')}\n`);
  if (a.refused || typeof a.ok !== 'boolean') return t.skip(`the warm Lean did not answer: the examples were not checked (${a.refused})`);
  assert.ok(a.ok && !a.diagnostics.some((d) => d.severity === 'error'), JSON.stringify(a.diagnostics));
});

// ---- site/human.js on a small stand-in for the page ----------------------------------------------------
const memory = (o = {}) => ({ o, getItem: (k) => o[k] ?? null, setItem: (k, v) => { o[k] = v; } });
const el = (o = {}) => ({ hidden: false, textContent: '', dataset: {}, on: {}, addEventListener(e, f) { this.on[e] = f; }, ...o });
function open(t, n, tab) {
  const m = n === 'send' ? main(`${t.id}/send/`) : page(t, n), key = m.match(/data-key="(\w+)"/)[1], js = el({ hidden: true }), nojs = el(), moved = [], on = {};
  const spans = cardData(t.id).cards.map((_, i) => el({ dataset: { n: String(i + 1) } }));
  const parts = n === 'send' ? { answers: el({ dataset: { key } }), github: el({ href: urlOf(t).href }), take: el({ textContent: text(m.match(/<pre class="plain take"[^>]*>([\s\S]*?)<\/pre>/)[1]) }), more: el({ value: '' }), cut: el({ hidden: true }), copy: el(), copied: el() }
    : { card: el({ hidden: true, dataset: { key, n: String(n), next: m.match(/data-next="([^"]+)"/)[1] } }), line: el({ value: '' }), said: el({ hidden: true }) };
  const world = { URL, navigator: {}, addEventListener: (e, f) => { on[e] = f; }, location: { hash: '', assign: (x) => moved.push(x) },
    document: { getElementById: (x) => parts[x] ?? null, querySelectorAll: (s) => (s === '#answers [data-n]' ? spans : s === 'main [data-js]' ? [js] : s === 'main [data-nojs]' ? [nojs] : []), querySelector: () => null } };
  Object.defineProperty(world, 'sessionStorage', { get: () => { if (tab === 'refused') throw new Error('SecurityError'); return tab; } });
  vm.runInNewContext(readFileSync(join(ROOT, 'site/human.js'), 'utf8'), world);
  return { ...parts, js, nojs, moved, on, spans, press: (value, line) => { if (line !== undefined) { parts.line.value = line; parts.line.on.input(); } parts.card.on.click({ target: { value } }); } };
}
test('yes, no and not sure all open the next card, and the end page has every answer', () => {
  const tab = memory(), sent = [['Yes', ''], ['No', ' why $& not? '], ['Not sure', '']];
  sent.forEach(([a, line], i) => { const c = open(T, i + 1, tab); assert.equal(c.said.hidden, true, 'nothing is chosen before'); assert.deepEqual([c.js.hidden, c.nojs.hidden], [false, true]); c.press(a, line); assert.deepEqual(c.moved, [`/human-needed/${ID}/answer/${i + 2}/`]); });
  const back = open(T, 2, tab); assert.equal(back.line.value, ' why $& not? '); assert.match(back.said.textContent, /^Your answer so far: No\./); assert.equal(back.said.hidden, false);
  const only = open(T, 5, tab); only.line.value = 'words without an answer'; only.line.on.input();
  const last = open(T, 8, tab); last.press('Yes'); assert.deepEqual(last.moved, [`/human-needed/${ID}/send/`]);
  const s = open(T, 'send', tab), q = () => new URL(s.github.href).searchParams;
  assert.deepEqual(s.spans.map((x) => x.textContent), ['Yes', 'No. why $& not?', 'Not sure', 'No answer yet', 'No answer yet. words without an answer', 'No answer yet', 'No answer yet', 'Yes']);
  assert.deepEqual([...q().get('answers').matchAll(/^(Answer: .*|Yes \/ no.*)$/gm)].map((x) => x[1].trim()), ['Answer: Yes', 'Answer: No', 'Answer: Not sure', 'Yes / no / not sure:', 'Yes / no / not sure:', 'Yes / no / not sure:', 'Yes / no / not sure:', 'Answer: Yes']);
  assert.equal(q().get('remarks'), 'Question 2: why $& not?\nQuestion 5: words without an answer'); assert.match(s.take.textContent, /Anything else:\nQuestion 2: why \$& not\?\nQuestion 5/);
  s.more.value = 'more'; s.answers.on.input(); assert.match(q().get('remarks'), /answer\nmore$/); assert.equal(open(T, 'send', tab).more.value, 'more');
});
test('the longest answers are cut in the address only, below 4,000 characters', () => {
  for (const t of with3) for (const letter of ['a', 'é', '𝔽']) {
    const tab = memory(), n = cardData(t.id).cards.length, long = letter.repeat(300 / letter.length);
    for (let i = 1; i <= n; i++) open(t, i, tab).press('Not sure', long);
    const s = open(t, 'send', tab), before = s.github.href; s.more.value = letter.repeat(5000); s.answers.on.input();
    for (const x of [before, s.github.href]) assert.ok(x.length <= 4000, `${t.id}: ${x.length}`);
    assert.equal(s.cut.hidden, false); assert.equal(s.take.textContent.split(long).length > n, true); assert.ok(s.take.textContent.includes(s.more.value));
    assert.equal(new URL(s.github.href).searchParams.get('answers').match(/Answer: Not sure/g).length, n, 'no answer is lost');
  }
});
test('if the browser keeps nothing, a card stays a plain page; sent answers are gone', () => {
  const full = { ...memory(), setItem() { throw new Error('QuotaExceededError'); } };
  for (const tab of ['refused', full]) { const c = open(T, 1, tab); assert.deepEqual([c.js.hidden, c.nojs.hidden], [true, false]); open(T, 'send', tab); }
  const tab = memory(), c = open(T, 1, tab); c.press('No', 'x'); tab.o['human-needed'] = '{}'; c.on.pageshow({}); assert.deepEqual([c.said.hidden, c.line.value], [true, '']);
});
