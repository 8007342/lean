// node --test scripts/     The pictures of scripts/pictures/finite.mjs: what they compute, what they say, and what they refuse.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { cardData, common, longest } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { SHAPES, character, colouring, finite, joined, largest, lcms, pairs, reach, smooth, solvable, subsetsOf } from './pictures/finite.mjs';
import { guide, lean, signsIn } from './site-review.mjs';

const near = (a, b) => assert.ok(Math.abs(a - b) < 1e-9, `${a} is not ${b}`);
// Every card with one of these pictures: its Lean text, the picture, and the picture as a page has it.
const mine = guide().theorems.flatMap((t) => (cardData(t.id)?.cards ?? []).filter((c) => c.picture && finite[c.picture.type]).map((c) => {
  const code = lean(t.id), text = c.lean.from === 'statement' ? code.claim : code.defs.find((d) => d.name === c.lean.from).body;
  return { name: `${t.id}: ${c.title}`, p: c.picture, text, svg: cardPicture(c.picture, text) };
}));
const said = (svg) => svg.match(/<figcaption>([\s\S]*?)<\/figcaption>/)[1].replace(/<[^>]+>/g, '').replace(/&quot;/g, '"').replace(/&#39;/g, "'").replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&');
const of = (type, show) => mine.find((x) => x.p.type === type && (!show || x.p.show === show || x.p[show])), caption = (type, show) => said(of(type, show).svg);

test('lists, least common multiples and subsets are computed as they are defined', () => {
  assert.deepEqual(smooth([2], 8), [1, 3, 5, 7, 9, 11, 13, 15]); assert.deepEqual(smooth([2, 5], 6), [1, 3, 7, 9, 11, 13]);
  const L = lcms(smooth([3], 6), 6); // 1, 2, 4, 5, 7, 8
  assert.deepEqual(L, [1, 1, 2, 4, 20, 140]); assert.deepEqual(lcms(smooth([2], 5), 5), [1, 1, 3, 15, 105]);
  assert.equal(subsetsOf(6, 3).length, 20); assert.equal(subsetsOf(2, 5).length, 0);
  assert.ok(joined([0, 1, 2], [0, 1, 5], 3) && !joined([0, 1, 2], [0, 4, 5], 3) && !joined([0, 1, 2], [0, 1, 2], 3));
});
test('the colouring is proper, uses every vertex once, and has the known number of colours', () => {
  for (const [n, k, c] of [[4, 2, 3], [5, 2, 5], [6, 3, 6]]) {
    const rows = colouring(n, k); assert.equal(rows.length, c, `J(${n}, ${k})`);
    assert.deepEqual(rows.flat().map(String).sort(), subsetsOf(n, k).map(String).sort());
    for (const r of rows) for (const s of r) for (const t of r) assert.ok(s === t || !joined(s, t, k));
  }
});
test('distances, and the unit distances of the small sets', () => {
  const ones = (s) => pairs(SHAPES[s]).filter((p) => p.d === 1).length, least = (s) => Math.min(...pairs(SHAPES[s]).map((p) => p.d));
  assert.deepEqual(['triangle', 'square', 'row', 'rhombus', 'flat', 'hexagon'].map(ones), [3, 4, 3, 5, 4, 12]);
  for (const s of ['triangle', 'square', 'row', 'rhombus', 'hexagon']) assert.equal(least(s), 1, s);
  near(least('flat'), 10 / 13);
});
test('characters are multiplicative, 0 only at 0, primitive, and their sums are measured right', () => {
  for (const [q, order] of [[3, 2], [5, 2], [5, 4], [7, 2], [11, 2], [13, 4]]) {
    const c = character(q, order), mul = ([a, b], [x, y]) => [a * x - b * y, a * y + b * x], same = (u, v) => { near(u[0], v[0]); near(u[1], v[1]); };
    assert.deepEqual(c[1], [1, 0]); assert.ok(c.every(([a, b], n) => (n ? Math.hypot(a, b) === 1 : !a && !b)) && c.some(([a], n) => n && a !== 1));
    for (let a = 0; a < q; a++) for (let b = 0; b < q; b++) same(mul(c[a], c[b]), c[(a * b) % q]);
    let most = 0; for (let m = 0; m < q; m++) { let s = [0, 0]; for (let n = m; n < m + 2 * q; n++) { s = [s[0] + c[n % q][0], s[1] + c[n % q][1]]; most = Math.max(most, Math.hypot(...s)); } }
    near(largest(q, order), most);
  }
  assert.deepEqual([3, 5, 7, 11, 13].map((q) => largest(q)), [1, 2, 2, 3, 4]);
});
test('which primes have a solution of Fermat’s equation, by trying all x, y, z', () => {
  for (const n of [1, 2, 3, 4]) for (const p of [2, 3, 5, 7, 11, 13, 17, 19]) {
    let any = false; const pw = (x) => Number(BigInt(x) ** BigInt(n) % BigInt(p));
    for (let x = 1; x < p; x++) for (let y = 1; y < p; y++) for (let z = 1; z < p; z++) any ||= (pw(x) + pw(y) - pw(z)) % p === 0;
    assert.equal(solvable(n, p), any, `exponent ${n}, prime ${p}`);
  }
  near(reach(1, Math.E, 9), 1); near(reach(2, Math.E ** 2, 1), 1);
});
test('each picture says in words what it shows', () => {
  assert.equal(mine.length, 34);
  assert.match(caption('smooth', 'numbers'), /every prime except 2.*1 is one of them.*0 is not, because it is not positive/);
  assert.match(caption('smooth', 'lcm'), /from a₀ to a₃\. The next one, a₄ = 9, does not\. The smallest number that all 4 divide is 105/);
  assert.match(caption('smooth', 'extra'), /Lean’s sum has the box with n = 0 as well, and that term is 1\/1 = 1/);
  assert.match(caption('subsets', 'pairs'), /Joined means exactly 2 in common/); assert.match(caption('colours'), /every way with 5 colours, and none works\. So the number is 6/);
  assert.match(caption('beyond'), /For k = 3, k \+ 1 is 4.*4 itself has an empty dot/); assert.match(caption('ruler'), /3² \+ 4² = 25 is 5/);
  assert.match(caption('plane', 'below'), /12 pairs.*Three times n is 21/); assert.match(caption('plane', 'most'), /largest count among these 3 is 5/);
  assert.match(caption('character', 'sum'), /1 \+ 1 − 1 \+ 1 − 1 − 1 = 0\. The absolute value of that is 0\. Adding the absolute values one by one would give 6/);
  assert.match(caption('character', 'stretch'), /added, 2, 3 and 4\. 2 is in, and 5 is out/); assert.match(caption('character', 'values'), /χ\(2\) · χ\(3\) = i · −i is χ\(1\) = 1/);
  assert.match(caption('remainders', 'equation'), /1³ \+ 4³ is 65, and 2³ is 8/); assert.match(caption('remainders', 'primes'), /Exponent 1: 2 has none\. Exponent 2: 2, 3 and 5 have none\. Exponent 3: 2, 7 and 13 have none/);
  const edge = mine.filter((x) => x.p.show === 'edge').map((x) => said(x.svg)); // the power is read from the Lean: 9 in one statement, 1 in the other
  assert.equal(edge.length, 2); assert.ok(edge.some((s) => /0\.429 to the left of 1/.test(s)) && edge.some((s) => /0\.910 to the left of 1/.test(s)));
});
test('captions have short sentences, and all writing stays inside the picture', () => {
  for (const { name, svg } of mine) {
    const w = longest(said(svg)); assert.ok(w.length <= 25, `${name}: ${w.join(' ')}`);
    assert.doesNotMatch(svg, /NaN|undefined|Infinity/, name);
    const [, W, H] = svg.match(/viewBox="0 0 ([\d.]+) ([\d.]+)"/).map(Number); assert.ok(W <= 320, `${name}: ${W} wide`);
    for (const [, x, y, anchor, cls, s] of svg.matchAll(/<text x="([-\d.]+)" y="([-\d.]+)" text-anchor="(\w+)"(?: class="(\w+)")?>([^<]*)</g)) {
      const long = [...s.replace(/&[#\w]+;/g, 'x')].length * (cls === 'big' ? 9.6 : 7.1), from = anchor === 'start' ? Number(x) : x - long / 2;
      assert.ok(from >= -2 && from + long <= W + 3 && y <= H + 1, `${name}: “${s}” leaves the picture (${from.toFixed(0)} to ${(from + long).toFixed(0)} of ${W}, ${y} of ${H})`);
    }
  }
});
test('a picture is about the Lean of its card, and wrong numbers are refused', () => {
  for (const { name, p } of mine) assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /the picture “/, name);
  const bad = (type, show, change, why) => { const x = of(type, show); assert.throws(() => cardPicture({ ...x.p, ...change }, x.text), why, `${type} ${JSON.stringify(change)}`); };
  bad('smooth', 'numbers', { without: [4] }, /list of primes/); bad('smooth', 'numbers', { show: 'xy' }, /"show" is xy/); bad('smooth', 'lcm', { n: 9 }, /from 1 to 5/);
  bad('subsets', 'pairs', { pairs: [[[0, 1], [0, 2]]] }, /3 different numbers/); bad('subsets', 'sets', { sets: [[0, 0, 1]] }, /different numbers below 6/); bad('colours', '', { k: 4 }, /must be 2 or 3/);
  bad('beyond', '', { to: 4 }, /must go beyond it/); bad('plane', 'most', { sets: ['square', 'flat'] }, /no distance below 1/); bad('plane', 'unit', { sets: ['xy'] }, /no points “xy”/); bad('ruler', '', { to: [0, 4] }, /two whole numbers/);
  bad('character', 'values', { q: 9 }, /odd prime/); bad('character', 'values', { q: 7 }, /divisible by 4/); bad('character', 'sum', { to: 20 }, /at most 8/); bad('character', 'sizes', { at: [3, 5, 9] }, /odd primes/);
  bad('remainders', 'equation', { z: 4 }, /not a solution/); bad('remainders', 'primes', { exponents: [4] }, /end with one that has a solution/); bad('remainders', 'add', { x: 1 }, /at least p/);
  bad('region', 'widths', { at: [2, 3] }, /from 3 on/); bad('region', 'edge', { c: 0 }, /"c" must be above 0/);
  assert.throws(() => cardPicture({ type: 'region' }, ''), /needs show/);
});
test('the signs that were read wrongly are read rightly', () => {
  const g = guide(), all = { ...g, glossary: [...g.glossary, ...common().signs] }, rows = (code) => signsIn(code, all).rows.map(([s]) => s);
  const has = (code, yes, no) => { const r = rows(code); for (const s of yes) assert.ok(r.includes(s), `${code}: ${s} is missing`); for (const s of no) assert.ok(!r.includes(s), `${code}: ${s} does not belong here`); };
  has("∑' n, f n", ["`∑' n, f n`"], ['`∑ p ∈ S, f p`']); has('∑ n ∈ S, f n', ['`∑ p ∈ S, f p`'], ["`∑' n, f n`"]);
  has('(s : Finset (ℝ^ d))', ['`ℝ^ d`'], ['`x ^ 4`']); has('x ^ n + 1', ['`x ^ 4`'], ['`ℝ^ d`']);
  has('∀ t ∈ Icc 0 T, P', ['`Icc a b`'], ['`Ico a b`']); has('∀ t ∈ Ico 0 T, P', ['`Ico a b`'], ['`Icc a b`']); has('Finset.Icc 0 n', [], ['`Icc a b`']);
  has('{s : Finset (Fin n) // #s = k}', ['`{s : A // …}`', '`#S`', '`Fin n`'], ['`{x y : ℤ}`']); has('theorem t {x y : ℤ} : x = y', ['`{x y : ℤ}`'], ['`{s : A // …}`']);
});
