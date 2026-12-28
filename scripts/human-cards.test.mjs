// node --test scripts/     The cards of Human Needed: their data, their checks, and the pages as generated.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import vm from 'node:vm';
import { LEVELS, around, bare, cardData, checkCards, common, find, longest, markLean, markMath, unasked } from './human-cards.mjs';
import { FUNCTIONS, cardPicture, factors, interval, LAWS, lawAt, primesTo } from './human-pictures.mjs';
import { guide, lean, signsIn, warning, TEMPLATE, FIELDS } from './site-review.mjs';
import { ASKED, checkAll, checkExample, exampleNote, exampleRow, examples, testLine } from './human-examples.mjs';
import { ROOT, contrast, esc, read } from './site-lib.mjs';

const g = guide(), shared = common(), with3 = g.theorems.filter((t) => cardData(t.id));
const ID = 'erdos-889-v0-gt-1', T = g.theorems.find((t) => t.id === ID);
const facts = (t = T, more = {}) => ({ id: t.id, code: lean(t.id), pieces: t.lines.map(([c]) => c), readings: g.definitions, ...more });
const main = (path) => read(`site/human-needed/${path}index.html`).match(/<main[\s\S]*<\/main>/)[0];
const text = (html) => html.replace(/<span class="vh">[^<]*<\/span>/g, '').replace(/<mark class="m-.">(<b>.<\/b>)?/g, '').replace(/<[^>]+>/g, '').replace(/&quot;/g, '"').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&#(\d+);/g, (_, n) => String.fromCharCode(n)).replace(/&#x(\w+);/g, (_, n) => String.fromCharCode(parseInt(n, 16))).replace(/&amp;/g, '&');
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
    ['a mark that has no colour', (d) => { const c = d.cards[0]; c.math = c.math.replace('[[a|', '[[d|'); c.lean.mark.d = c.lean.mark.a; delete c.lean.mark.a; }, /card 1 .*the mark d has no colour/],
    ['a question about our words', (d) => { d.cards[0].ask = 'Is it clear that n is a number?'; }, /card 1 .*asks if something is clear/],
    ['a reason for “yes”', (d) => { d.cards[0].explain = 'Why it holds: every number has one.'; }, /card 1 .*why the claim is true/],
    ['an unknown warning', (d) => { d.cards[0].miss[0].common = 'xy'; }, /card 1 .*there is no warning “xy”/],
    ['a warning that does not say what happens here', (d) => { delete d.cards[0].miss[0].here; }, /needs "here"/],
    ['a warning about words that are not there', (d) => { d.cards[0].miss[0].words = '1 / 0'; }, /“1 \/ 0” is not in the Lean/],
    ['an unknown level', (d) => { d.cards[0].miss[0].level = 'red'; }, /"level" is red, not one of easy, changes/],
    ['three warnings', (d) => { d.cards[0].miss = Array(3).fill(d.cards[0].miss[0]); }, /3 warnings, and 2 is the most/],
    ['no picture and no reason', (d) => { delete d.cards[1].picture; }, /card 2 .*needs a "picture", or "noPicture"/],
    ['a reason that says nothing', (d) => { delete d.cards[1].picture; d.cards[1].noPicture = 'later'; }, /card 2 .*"noPicture" with the reason/],
    ['a picture and a reason for none', (d) => { d.cards[1].noPicture = 'Nothing here can be drawn honestly.'; }, /card 2 .*also "noPicture"/],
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
  assert.equal(markLean(html, 'ab < cd\n  ef', [[1, 12, 'a']]), '<pre class="shiki"><code><span class="h1">a<mark class="m-a"><span class="vh">mark </span><b>a</b><span class="vh">: </span>b</mark></span><mark class="m-a"> &#x3C; cd</mark>\n  <mark class="m-a">ef<span class="vh"> (end of a) </span></mark></code></pre>');
  assert.throws(() => markLean(html, 'ab', []), /not the Lean/);
  assert.equal(markMath('x [[a|y]].', esc), 'x <mark class="m-a"><span class="vh">mark </span><b>a</b><span class="vh">: </span>&#8288;y<span class="vh"> (end of a) </span></mark>.');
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
test('text and lines of the pictures can be seen: contrast 4.5 and 3, light and dark', () => {
  const own = read('site/review.css'), css = read('site/site.css'), of = (name, n) => [...css.matchAll(new RegExp(`--${name}:(#\\w+)`, 'g'))].map((m) => m[1].replace(/^#(\w)(\w)(\w)$/, '#$1$1$2$2$3$3'))[n], mark = (name, n) => [...own.matchAll(new RegExp(`--${name}:(#\\w{6})`, 'g'))][n][1];
  const mix = (a, b, p) => `#${[1, 3, 5].map((j) => Math.round(parseInt(a.slice(j, j + 2), 16) * p + parseInt(b.slice(j, j + 2), 16) * (1 - p)).toString(16).padStart(2, '0')).join('')}`;
  const share = (rule) => Number(own.match(rule)[1]) / 100, pale = share(/\.pic \.off\{fill:none;stroke:color-mix\(in srgb,var\(--soft\) (\d+)%,var\(--bg\)\)\}/), many = share(/\.pic \.t0\{fill:color-mix\(in srgb,var\(--k0\) (\d+)%,var\(--bg\)\)\}/), glass = Number(own.match(/\.pic \.pane\{fill:var\(--link\);fill-opacity:(\.\d+)\}/)[1]), tint = share(/\.pic \.in\{fill:color-mix\(in srgb,var\(--link\) (\d+)%,var\(--bg\)\)/);
  for (const n of [0, 1]) {
    const [bg, ink, soft, link] = ['bg', 'ink', 'soft', 'link'].map((x) => of(x, n));
    for (const [what, ground] of [['the page', bg], ['two .pane', mix(link, mix(link, bg, glass), glass)], ['three .pane', mix(link, mix(link, mix(link, bg, glass), glass), glass)], ['.in', mix(link, bg, tint)], ['.hit', mark('ma', n)]]) assert.ok(contrast(ink, ground) >= 4.5, `text on ${what}`);
    for (const i of [0, 1, 2, 3]) { assert.ok(own.includes(`.pic .t${i}{fill:color-mix(in srgb,var(--k${i}) ${many * 100}%,var(--bg))}`)); assert.ok(contrast(ink, mix(of(`k${i}`, n), bg, many)) >= 4.5, `text on .t${i}`); }
    for (const [what, line] of [['.line', ink], ['.in', link], ['.hit', mark('la', n)], ['.out', soft], ['.off', mix(soft, bg, pale)]]) assert.ok(contrast(line, bg) >= 3, `${what}: ${contrast(line, bg).toFixed(2)}`);
  }
});
test('a card has everything that its question needs', () => {
  for (const { t, c, m } of every) {
    const name = `${t.id}, card ${c.n}`, boxes = [...m.matchAll(/<pre class="shiki"[^>]*>([\s\S]*?)<\/pre>/g)].map((x) => text(x[1]));
    // The whole Lean is there: in sight, or below "Show all" where the first box has only the lines around the marks.
    const L = c.text.trimEnd().split('\n'), short = boxes[0].includes('lines left out'), rows = boxes[0].split('\n'); assert.equal(boxes[short ? 1 : 0], L.join('\n'), `${name}: the Lean is the Lean`);
    if (short) {
      let i = 0; for (const r of rows) { const n = r.match(/^… (\d+) lines left out …$/); if (n) i += Number(n[1]); else assert.equal(r, L[i++], name); } assert.equal(i, L.length, `${name}: each line is shown or counted`);
      for (const [a, b] of c.found) for (const s of c.text.slice(a, b).split('\n')) assert.ok(rows.some((r) => r.includes(s.trim())), `${name}: ${s} is in sight`);
      assert.ok(m.indexOf('lines left out') < m.indexOf(`<summary>Show all ${L.length} lines</summary>`)); assert.equal(m.match(/<pre class="shiki"[^>]*>[\s\S]*?<\/pre>/)[0].match(/end of/g)?.length ?? 0, c.found.length, name);
    }
    if (c.kind === 'source') assert.doesNotMatch(m, /<div class="uses">/, `${name}: the definitions are closed`);
    for (const d of [...c.uses, ...c.deeper]) assert.ok(boxes.includes(d.body.trimEnd()), `${name}: ${d.name}`);
    const need = new Set(); const look = (code, self) => { for (const d of lean(t.id).uses(code, self)) if (d.name !== c.lean.from && !need.has(d.name)) { need.add(d.name); look(d.body, d.name); } }; look(c.text, c.lean.from);
    assert.deepEqual([...c.uses, ...c.deeper].map((d) => d.name).sort(), [...need].sort(), name);
    assert.equal(new Set([...m.matchAll(/<mark class="m-(.)"><span class="vh">mark <\/span><b>/g)].map((x) => x[1])).size, new Set(c.found.map((x) => x[2])).size, name);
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
test('a long Lean text shows its first line and the lines around the marks', () => {
  const lines = Array.from({ length: 12 }, (_, i) => `l${i}`), src = lines.join('\n'), html = `<pre><code>${src}</code></pre>`, at = (s) => [src.indexOf(s), src.indexOf(s) + s.length, 'a'];
  assert.equal(around(html, src, [at('l8')]), '<pre><code>l0\n<span class="gap">… 6 lines left out …</span>\nl7\nl8\nl9\nl10\nl11</code></pre>', 'two lines at the end are not worth it');
  assert.equal(around(html, src, []).split('\n').length, 7); assert.equal(around(html, src, [at('l2'), at('l6'), at('l9\nl10')]), null); const said = 'a\n/-- one\ntwo\nthree -/\nb'; assert.equal(around(`<pre>${said}</pre>`, said, [[said.length - 1, said.length, 'a']]), '<pre>a\n<span class="gap">… 3 lines left out …</span>\nb</pre>', 'no half remark'); assert.throws(() => around('<pre><code>a</code></pre>', src, []), /other lines/);
  const long = every.filter(({ m }) => m.includes('lines left out')); assert.ok(long.some(({ t, c }) => t.id === 'ns-clay-definitions' && c.kind === 'source') && long.length > 10, `${long.length}`);
});
test('three equal answers, none chosen, and each leads on; without a script there is a way on too', () => {
  for (const { t, c, m } of every) {
    const next = `/human-needed/${t.id}/${c.n === c.of ? 'send/' : `answer/${c.n + 1}/`}`;
    assert.deepEqual([...m.slice(m.indexOf('<section class="ask">')).matchAll(/<button type="button" class="btn" value="([^"]+)">/g)].map((x) => x[1]), ['Yes', 'No', 'Not sure']);
    assert.match(m, new RegExp(`<div id="card" data-js hidden data-key="[0-9a-f]{16}" data-n="${c.n}" data-next="${next}"[ >]`)); assert.ok(m.includes(`<a class="btn go" href="${next}">`));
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
    cards.forEach((c, i) => assert.ok(q.get('answers').includes(`\n${i + 1}. ${c.title}\n`) && text(m).includes(`\n${i + 1}. ${c.ask}\n`), `${t.id}, card ${i + 1}`)); assert.ok(q.get('answers').includes(`/human-needed/${t.id}/`)); assert.ok(u.href.length < 3500, `${t.id}: ${u.href.length}`); // 4,000 is the limit, with the reader's own words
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
const memory = (o = {}) => ({ o, getItem: (k) => o[k] ?? null, setItem: (k, v) => { o[k] = v; }, removeItem: (k) => { delete o[k]; } }), FULL = { ...memory(), setItem() { throw new Error('QuotaExceededError'); } };
const el = (o = {}) => ({ hidden: false, textContent: '', dataset: {}, on: {}, addEventListener(e, f) { this.on[e] = f; }, ...o });
function open(t, n, tab, { note = '', key: other } = {}) { // `note` is what the browser itself put into the field, `other` another text or fingerprint
  if (n === 'thanks') { const p = { thanks: el(), forget: el(), forgotten: el() }, js = el({ hidden: true }); vm.runInNewContext(read('site/human.js'), { location: { hash: '' }, addEventListener() {}, document: { getElementById: (x) => p[x] ?? null, querySelectorAll: (q) => (q === 'main [data-js]' ? [js] : []) }, get sessionStorage() { if (tab === 'refused') throw new Error('SecurityError'); return tab; } }); return { ...p, js }; }
  const m = n === 'send' ? main(`${t.id}/send/`) : page(t, n), key = other ?? m.match(/data-key="(\w+)"/)[1], clip = [], js = el({ hidden: true }), nojs = el(), moved = [], on = {};
  const spans = cardData(t.id).cards.map((_, i) => el({ dataset: { n: String(i + 1) } }));
  const parts = n === 'send' ? { answers: el({ dataset: { key } }), github: el({ href: urlOf(t).href }), take: el({ textContent: text(m.match(/<pre class="plain take"[^>]*>([\s\S]*?)<\/pre>/)[1]) }), more: el({ value: note }), cut: el({ hidden: true }), copy: el({ textContent: 'Copy the text' }), copied: el() }
    : { card: el({ hidden: true, dataset: { key, n: String(n), next: m.match(/data-next="([^"]+)"/)[1], ...Object.fromEntries([...m.matchAll(/data-(same|id|title)="([^"]*)"/g)].map((x) => [x[1], text(x[2])])) } }), line: el({ value: '' }), said: el({ hidden: true }), ...(m.includes('id="offer"') ? { offer: el({ hidden: true }), offered: el() } : {}) };
  parts.question = el({ focused: 0, focus() { this.focused++; } });
  const world = { URL, navigator: { clipboard: { writeText: async (x) => clip.push(x) } }, addEventListener: (e, f) => { on[e] = f; }, location: { hash: '', assign: (x) => moved.push(x) },
    document: { getElementById: (x) => parts[x] ?? null, querySelectorAll: (s) => (s === '#answers [data-n]' ? spans : s === 'main [data-js]' ? [js] : s === 'main [data-nojs]' ? [nojs] : []), querySelector: () => null } };
  Object.defineProperty(world, 'sessionStorage', { get: () => { if (tab === 'refused') throw new Error('SecurityError'); return tab; } });
  vm.runInNewContext(readFileSync(join(ROOT, 'site/human.js'), 'utf8'), world);
  return { ...parts, js, nojs, moved, on, clip, spans, press: (value, line) => { if (line !== undefined) { parts.line.value = line; parts.line.on.input(); } parts.card.on.click({ target: { value } }); } };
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
// Cards that stand in more than one statement, by the fingerprint that the page has.
const sameOf = (m) => m.match(/data-same="(\w+)"/)?.[1], shares = Map.groupBy(every.filter((x) => sameOf(x.m)), (x) => sameOf(x.m));
test('one definition with the same marks is one card, whichever statement it stands in', () => {
  const defs = every.filter(({ c }) => c.kind === 'definition' && c.lean.from !== 'statement'), groups = Map.groupBy(defs, ({ c }) => JSON.stringify([c.lean, c.text]));
  for (const [k, all] of groups) for (const { t, c, m } of all) {
    for (const f of ['title', 'math', 'explain', 'ask', 'unsure', 'pic', 'miss']) assert.deepEqual(c[f], all[0].c[f], `${t.id}, card ${c.n}, and ${all[0].t.id}, card ${all[0].c.n}: “${f}” differs for the same Lean ${k}`);
    assert.equal(Boolean(sameOf(m)), all.length > 1, `${t.id}, card ${c.n}`); assert.equal(sameOf(m), sameOf(all[0].m));
  }
  assert.ok(shares.size >= 10 && [...shares.values()].every((l) => new Set(l.map((x) => x.t.id)).size === l.length));
  for (const { c, m } of every) if (c.kind !== 'definition' || c.lean.from === 'statement') assert.equal(sameOf(m), undefined);
});
test('an answer about the same definition is offered, never filled in, and named where it is sent', () => {
  const [A, B, C] = shares.get(sameOf(page(g.theorems.find((t) => t.id === 'ns-scaling'), 1))), tab = memory(), title = (x) => x.m.match(/data-title="([^"]*)"/)[1];
  const press = (s, value) => s.offer.on.click({ target: { value } });
  assert.equal(open(B.t, B.c.n, tab).offer.hidden, true, 'nothing to offer yet'); open(A.t, A.c.n, tab).press('No', ' not $& mine ');
  const b = open(B.t, B.c.n, tab); assert.equal(b.offer.hidden, false); assert.equal(b.offered.textContent, `You answered this in “${title(A)}”: No. You wrote: “not $& mine” Keep it?`);
  assert.deepEqual([b.said.hidden, b.line.value, b.moved.length], [true, '', 0]); assert.equal(open(B.t, 'send', tab).spans[B.c.n - 1].textContent, 'No answer yet', 'an offer is no answer');
  press(b, 'again'); assert.deepEqual([b.offer.hidden, b.question.focused, b.moved.length], [true, 1 + 1, 0]); assert.equal(open(B.t, 'send', tab).spans[B.c.n - 1].textContent, 'No answer yet');
  const again = open(B.t, B.c.n, tab); press(again, 'keep'); assert.equal(again.moved.length, 1);
  const s = open(B.t, 'send', tab), said = `Answer: No (kept from ${A.t.id})`; assert.equal(s.spans[B.c.n - 1].textContent, `No, kept from “${title(A)}”. not $& mine`); assert.ok(s.take.textContent.includes(said) && new URL(s.github.href).searchParams.get('answers').includes(said));
  const kept = open(B.t, B.c.n, tab); assert.equal(kept.offer.hidden, true); assert.match(kept.said.textContent, /^Your answer so far: No, kept from “/);
  kept.line.value = 'and mine'; kept.line.on.input(); assert.match(open(B.t, 'send', tab).spans[B.c.n - 1].textContent, /^No, kept from “.*”\. and mine$/, 'another line does not hide where the answer is from');
  kept.press('Yes', ''); assert.equal(open(B.t, 'send', tab).spans[B.c.n - 1].textContent, 'Yes', 'an own answer is one’s own'); assert.match(open(C.t, C.c.n, tab).offered.textContent, new RegExp(`“${title(B)}”: Yes\\. Keep`)); assert.equal(open(A.t, 'send', tab).spans[A.c.n - 1].textContent, 'No. not $& mine', 'the first statement keeps its answer');
  const th = open(A.t, 'thanks', tab); assert.equal(th.js.hidden, false); assert.equal(tab.o['human-needed'], '{}'); assert.equal(open(C.t, C.c.n, tab).offer.hidden, false, 'sent answers can still be offered');
  th.forget.on.click(); assert.equal(tab.o['human-needed-same'], undefined); assert.equal(th.forgotten.textContent, 'Forgotten.'); assert.equal(open(C.t, C.c.n, tab).offer.hidden, true); assert.equal(open(A.t, 'thanks', tab).js.hidden, true, 'nothing to forget');
  // The address stays short when every answer that can be kept is kept.
  for (const x of new Set([...shares.values()].flat().map((y) => y.t))) { const two = memory(); for (const l of shares.values()) { const from = l.find((y) => y.t !== x), to = l.find((y) => y.t === x); if (to) { open(from.t, from.c.n, two).press('Not sure', ''); press(open(x, to.c.n, two), 'keep'); } } const u = open(x, 'send', two); assert.ok(u.github.href.length <= 4000 && u.cut.hidden, `${x.id}: ${u.github.href.length}`); }
});
test('after an answer the focus is on the heading of the next page, once, and the heading says which question it is', () => {
  const tab = memory(); assert.equal(open(T, 1, tab).question.focused, 0, 'not on a first visit'); open(T, 1, tab).press('Yes'); assert.equal(open(T, 2, tab).question.focused, 1); assert.equal(open(T, 2, tab).question.focused, 0, 'not when the page is loaded again');
  for (const { t, c, m } of every) { assert.match(m, new RegExp(`<p class="kicker" id="where">.*Question ${c.n} of ${c.of}.*</p>\\n<h1 id="question" tabindex="-1" aria-describedby="where${sameOf(m) ? ' offered' : ''}">`), `${t.id}, card ${c.n}`); }
  assert.match(main(`${ID}/send/`), /<h1 id="question" tabindex="-1" aria-describedby="where">Your answers/);
});
test('if the browser keeps nothing, a card stays a plain page; sent answers are gone', () => {
  for (const tab of ['refused', FULL]) { const c = open(T, 1, tab); assert.deepEqual([c.js.hidden, c.nojs.hidden], [true, false]); open(T, 'send', tab); }
  const tab = memory(), c = open(T, 1, tab); c.press('No', 'x'); tab.o['human-needed'] = '{}'; c.on.pageshow({}); assert.deepEqual([c.said.hidden, c.line.value], [true, '']);
});
const remarks = (s) => new URL(s.github.href).searchParams.get('remarks'), write = (s, words) => { s.more.value = words; s.answers.on.input(); };
test('words reach the link and the text as they are, and are gone from both when deleted', () => {
  const s = open(T, 'send', memory()), before = s.github.href, note = 'Costs $& and $1 & more?\nYes / no / not sure: #2';
  assert.equal(remarks(s), null); write(s, note); assert.equal(remarks(s), note); assert.ok(s.take.textContent.includes(`Anything else:\n${note}\n`)); assert.deepEqual([s.js.hidden, s.nojs.hidden, s.cut.hidden], [false, true, true]);
  write(s, ''); assert.equal(remarks(s), null); assert.doesNotMatch(s.take.textContent, /Costs/); assert.equal(new URL(s.github.href).searchParams.get('answers'), new URL(before).searchParams.get('answers'));
});
test('a long text is cut in the link only, and the page says so', () => {
  for (const unit of ['word ', 'é', '𝔽', '\n']) for (const t of with3) {
    const note = `a${unit.repeat(5000)}z`, s = open(t, 'send', memory()); write(s, note);
    assert.ok(s.github.href.length <= 4000 && s.github.href.length > 3950, `${t.id}: ${s.github.href.length}`);
    assert.ok(note.startsWith(remarks(s).replace(/ \[…\]$/, ''))); assert.doesNotMatch(remarks(s), /\uFFFD/); assert.ok(s.take.textContent.includes(note));
    assert.equal(s.cut.hidden, false); assert.match(s.cut.textContent, /too long for the link/); write(s, 'short'); assert.equal(s.cut.hidden, true);
  }
});
test('the copy button copies the text and says so once', async () => {
  const s = open(T, 'send', memory(), { note: 'n' }); await s.copy.on.click();
  assert.deepEqual(s.clip, [s.take.textContent]); assert.deepEqual([s.copied.textContent, s.copy.textContent], ['Copied', 'Copy the text']); s.answers.on.input(); assert.equal(s.copied.textContent, '');
  let changes = 0; Object.defineProperty(s.copied, 'textContent', { get: () => '', set: () => { changes++; } }); s.answers.on.input(); assert.equal(changes, 0, 'nothing is announced while the reader types');
  assert.doesNotMatch(main(`${ID}/send/`), /<button[^>]*aria-live/);
});
test('answers are still there after a step back, for the same statement and text only, until the thanks page', () => {
  const other = g.theorems.find((t) => t.id === 'mertens-third'), tab = memory(), first = open(T, 'send', tab); assert.ok(!/note/.test(JSON.stringify(tab.o)), 'no words are kept before the reader writes');
  open(T, 2, tab).press('No'); write(first, 'a “note”\n2');
  const again = open(T, 'send', tab); assert.equal(again.more.value, 'a “note”\n2'); assert.equal(remarks(again), 'a “note”\n2'); assert.match(again.take.textContent, /Answer: No/); assert.equal(again.spans[1].textContent, 'No');
  const two = open(other, 'send', tab); assert.equal(two.more.value, ''); assert.equal(two.spans[1].textContent, 'No answer yet'); open(other, 1, tab).press('Yes'); assert.equal(open(T, 'send', tab).spans[0].textContent, 'No answer yet');
  const changed = open(T, 'send', tab, { key: 'f'.repeat(16) }); assert.deepEqual([changed.more.value, changed.spans[1].textContent], ['', 'No answer yet'], 'another fingerprint');
  open(T, 'thanks', tab); assert.deepEqual(tab.o, { 'human-needed': '{}' }, 'no answer is left'); assert.equal(open(T, 'send', tab).more.value, '');
  assert.match(read('site/human-needed/thanks/index.html'), /<script[^>]*src="\/human\.js[^>]*>[\s\S]*<h1 id="thanks">/);
});
test('the browser’s own Back button from the thanks page does not bring sent answers back', () => {
  const state = (s) => [s.more.value, remarks(s), s.spans[1].textContent], fill = (tab) => { open(T, 2, tab).press('No'); const s = open(T, 'send', tab); write(s, 'mine'); return s; }, full = ['mine', 'mine', 'No'], empty = ['', null, 'No answer yet'];
  const tab = memory(), s = fill(tab); s.on.pageshow({ persisted: true }); assert.deepEqual(state(s), full, 'back from another page');
  open(T, 'thanks', tab); s.on.pageshow({ persisted: true }); assert.deepEqual(state(s), empty, 'the page was kept in memory'); assert.doesNotMatch(s.take.textContent, /Answer:|mine/);
  assert.deepEqual(state(open(T, 'send', tab, { note: 'mine' })), empty, 'the browser fills the field before the script');
  const late = open(T, 'send', tab); late.more.value = 'mine'; late.on.pageshow({ persisted: false }); assert.deepEqual(state(late), empty, 'or after it');
  const next = fill(tab); next.on.pageshow({ persisted: false }); assert.deepEqual(state(next), full, 'new answers are kept again');
  for (const no of ['refused', FULL]) { const x = open(T, 'send', no); write(x, 'mine'); open(T, 'thanks', no); x.on.pageshow({ persisted: true }); assert.equal(remarks(x), 'mine', 'nothing was kept, so nothing is cleared'); assert.equal(remarks(open(T, 'send', no, { note: 'mine' })), 'mine'); }
});
test('a browser that refuses to keep anything, or gives back nonsense, changes nothing else', () => {
  for (const tab of ['refused', FULL, memory({ 'human-needed': '{' })]) { const s = open(T, 'send', tab, { note: 'n' }); assert.equal(remarks(s), 'n'); write(s, 'more'); assert.equal(remarks(s), 'more'); assert.ok(s.take.textContent.includes('\nmore\n')); }
});

test('the source card on early trouble names the earlier Lean proof for flows that repeat, before the one for all of space', () => {
  const { explain } = JSON.parse(read('lean/human/ns-space-trouble-early.json')).cards.at(-1);
  assert.match(explain, /For flows that repeat, a Lean proof was there before ours: Toromi, by Adam Hyland, .* viscosity 1 and mean velocity 0\..* Tau Ceti/);
});

test('the source card on coming to rest names the earlier Lean proof for flows in space, and what it rests on', () => {
  const { explain } = JSON.parse(read('lean/human/ns-comes-to-rest.json')).cards.at(-1);
  assert.match(explain, /For flows in space, a Lean proof was there before ours: A pulso, by Adam Hyland, of 26 December 2026\. .* viscosity 1 and mean velocity 0\..* balance of the energy in the project Toromi, by the same author, of 10 December 2026\..* theorem-b/);
});

/** Must the source card name a Lean proof by others? Yes if our own page says that one exists, or that one was there before ours. */
const earlier = (e) => ['exists', 'stronger'].includes(e?.formal) || /\bbefore (?:us|ours)\b/.test(e?.text ?? '');
/** Does a sentence of the text speak of a Lean proof by others? “The Lean asks for more” and “our Lean” do not. */
const namesOne = (explain) => explain.split(/(?<=[.?!])\s+/).some((s) => /\bLean\b/.test(s) && /\b(?:pro(?:of|ofs|ve|ves|ved)|project)\b/.test(s) && /\bbefore (?:us|ours)\b|\bprojects?\b|\bcollection\b|\bMathlib\b/.test(s));
test('if our page names an earlier Lean proof, the source card does so too', () => {
  for (const no of ['The Lean definitions come from a public collection by Google DeepMind.', 'We have not read the paper. Our Lean says “at least 3”.', 'We rely on that project.']) assert.equal(namesOne(no), false, no);
  assert.equal(earlier({ formal: 'none' }), false); assert.equal(earlier({ formal: 'part', text: 'Tau Ceti proved this in Lean before us.' }), true);
  const all = JSON.parse(read('lean/problems.json')).problems.filter((p) => p.module && earlier(p.elsewhere)); assert.ok(all.length > 30);
  assert.deepEqual(all.filter((p) => !namesOne(cardData(p.id).cards.at(-1).explain)).map((p) => p.id), []);
});

// ---- is there anything like this? ------------------------------------------------------------------------
const TESTED = { kind: 'tested', words: 'Yes: take n = 5.', tests: [{ file: 'LeanBoard/Vacuity/NumberTheory.lean', at: 'theorem chi3_primitive' }] };
test('every statement has an example or a reason, and each test is in its Lean file', () => {
  const all = examples(), ids = g.theorems.map((t) => t.id), problems = JSON.parse(read('lean/problems.json')).problems;
  assert.equal(ids.length, 67); assert.deepEqual(Object.keys(all).sort(), problems.filter((p) => p.module).map((p) => p.id).sort()); checkAll(ids);
  assert.throws(() => checkAll([...ids, 'new-one']), /examples\.json: new-one has no entry/);
  assert.throws(() => checkAll(ids.slice(1)), new RegExp(`${ids[0]}: there is no such statement`));
  // The kinds are those of the table that was written with the tests.
  const rows = new Map([...read('research/lean/vacuity.md').matchAll(/^\| `(\w+)` \|[^|]*\| ([^|]+?) \|/gm)].map((m) => [m[1], m[2]]));
  assert.equal(rows.size, 67);
  for (const p of problems.filter((x) => x.module)) { const said = rows.get(p.module); assert.equal(all[p.id].kind, /trivial/.test(said) ? 'trivial' : /^no test/.test(said) ? 'none' : /^known/.test(said) ? 'known' : 'tested', `${p.id}: ${said}`); }
});

test('an example that is wrong stops the build, and the message says why', () => {
  const src = 'theorem ab : 1 = 1 := rfl\n\nexample : 2 = 2 := rfl\n\nexample :\n    3 = 3 := by simp [ab]\n';
  assert.equal(testLine(src, 'theorem ab'), 1); assert.equal(testLine(src, 'example : 3 = 3'), 5);
  for (const [at, why] of [['theorem a', /not the beginning|not in the Lean/], ['theorem b', /is not in the Lean/], ['example', /occurs 2 times/], ['2 = 2', /must begin with/], ['theorem', /must begin with/]]) assert.throws(() => testLine(src, at), why, at);
  assert.throws(() => testLine('-- theorem ab', 'theorem ab'), /not the beginning/);
  assert.equal(checkExample('x', TESTED).tests[0].line > 1, true);
  for (const [change, why] of [[{ kind: 'maybe' }, /"kind" is maybe/], [{ words: '' }, /"words" is missing/], [{ words: 'Yes: $x$.' }, /plain text/], [{ words: 'Take 5.' }, /begin with “Yes”/], [{ kind: 'trivial' }, /begin with “Only”/],
    [{ kind: 'none', words: 'This needs no test.' }, /names one/], [{ tests: [] }, /needs "tests"/], [{ words: `Yes: ${'a '.repeat(25)}.` }, /26 words/], [{ words: 'Yes. A. B. C.' }, /4 sentences/],
    [{ tests: [{ file: 'LeanBoard/Vacuity/No.lean', at: 'theorem a' }] }, /there is no file/], [{ tests: [{ ...TESTED.tests[0], at: 'theorem chi4' }] }, /“theorem chi4” is not in the Lean/]]) assert.throws(() => checkExample('x', { ...TESTED, ...change }), why);
});

test('the example stands on the card of the whole claim and on the theorem page, and claims no more than it is', () => {
  const all = examples(), flat = (s) => text(s).replace(/\s+/g, ' ');
  for (const { t, c, m } of every) {
    assert.equal(m.split('class="like"').length - 1, c.kind === 'whole' ? 1 : 0, `${t.id}, card ${c.n}`);
    if (c.kind !== 'whole') continue;
    const note = m.match(/<section class="like">[\s\S]*?<\/section>/)[0], x = checkExample(t.id, all[t.id]), row = read(`site/p/${t.id}/index.html`).match(new RegExp(`<h3>[^\\n]*${ASKED.replace('?', '\\?')}</h3>\\n([\\s\\S]*?)</li>`))?.[1];
    assert.ok(row, `${t.id}: not on the theorem page`);
    for (const s of [note, row]) {
      assert.ok(flat(s).includes(flat(esc(x.words))), t.id); assert.equal((s.match(/#L\d+"/g) ?? []).length, x.tests.length);
      for (const u of x.tests) assert.ok(new RegExp(`/blob/[0-9a-f]{40}/lean/${u.file.replaceAll('.', '\\.')}#L${u.line}"`).test(s), `${t.id}: ${u.at}`);
    }
    assert.match(note, /does not tell you if the Lean means/); assert.match(row, /not (?:by )?a person/); assert.match(row, /does not show that the statement means what its title says/);
    assert.equal(note.includes('<figure'), !!x.picture, t.id); assert.ok(m.indexOf('class="like"') < m.indexOf('<section class="ask">'));
  }
  assert.equal(exampleRow('new-one'), ''); assert.throws(() => exampleNote('new-one', ''), /has no entry/);
  assert.match(all['liouville-space'].words, /^Only constant functions/);
});

test('the Lean on a card is broken into lines at every width, so that no mark is cut off', () => {
  const css = read('site/review.css'), at = css.indexOf('main pre{white-space:pre-wrap'); assert.ok(at > 0); assert.equal((css.slice(0, at).match(/\{/g) ?? []).length, (css.slice(0, at).match(/\}/g) ?? []).length, 'the rule stands outside of any @media');
});
test('the link on the source card says whose Lean file it is', () => {
  for (const p of JSON.parse(read('lean/problems.json')).problems.filter((x) => x.module && x.sourceUrl)) {
    const n = JSON.parse(read(`lean/human/${p.id}.json`)).cards.length, page = read(`site/human-needed/${p.id}/answer/${n}/index.html`), ours = p.sourceUrl.startsWith('https://github.com/8007342/lean/');
    assert.equal(page.includes('Our Lean file with this statement'), ours, p.id); assert.equal(page.includes('The Lean file in that collection'), !ours, p.id);
  }
});
