// node --test scripts/     The pictures about dominoes and missing squares: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { cover, covers, dominoes, fourGone, isDark, left, near, numbers } from './pictures/dominoes.mjs';
import { ROOT } from './site-lib.mjs';
import { lean } from './site-review.mjs';

const code = lean('dominoes'), drawn = cardData('dominoes').cards.flatMap((c, i) => (c.picture ? [{ n: i + 1, p: c.picture, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }] : [])).map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.find((x) => x.p.type === type), equal = (B) => { const [d, l] = numbers(B); return d === l; };
const no = (type, from, to) => { const x = of(type), t = x.text.replace(/\s+/g, ' '); assert.ok(t.includes(from), from); assert.throws(() => cardPicture(x.p, t.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };
/** All sets of at most k elements of a list. */
const some = (L, k, from = 0) => (k ? [[], ...L.slice(from).flatMap((x, i) => some(L, k - 1, from + i + 1).map((t) => [x, ...t]))] : [[]]);
const exactly = (L, k) => some(L, k).filter((t) => t.length === k);

test('at most three missing squares, sides from 2 to 5: a covering exists exactly if the numbers are equal', () => {
  for (let m = 2; m <= 5; m++) for (let n = m; n <= 5; n++) for (const S of some(left({ m, n }), 3)) { const B = { m, n, S }, T = cover(B); if (!!T !== equal(B) || (T && !covers(B, T))) assert.fail(JSON.stringify(B)); }
});
test('four missing squares: the example works on every small board, and on 4 by 4 it is 80 of 784', () => {
  for (let m = 2; m <= 8; m++) for (let n = 2; n <= 8; n++) if ((m * n) % 2 === 0 && m * n !== 4) { const B = { m, n, S: fourGone(m, n) }; assert.equal(new Set(B.S.map(String)).size, 4); assert.equal(left(B).length, m * n - 4); assert.ok(equal(B) && !cover(B), `${m} by ${n}`); }
  const B = exactly(left({ m: 4, n: 4 }), 4).map((S) => ({ m: 4, n: 4, S })).filter(equal); assert.equal(B.length, 784); assert.equal(B.filter((b) => !cover(b)).length, 80);
  const row = { m: 1, n: 4, S: [[0, 1], [0, 2]] }; assert.ok(equal(row) && !cover(row)); for (const S of exactly(left({ m: 3, n: 5 }), 4)) assert.ok(!equal({ m: 3, n: 5, S }));
});
test('the 65 small boards of the Lean file are all the boards where nothing can be taken out, up to turning and mirroring', () => {
  const src = readFileSync(join(ROOT, 'lean/LeanBoard/Gomory/Bases.lean'), 'utf8').split('def baseTilings')[1].split('theorem bases_checked')[0], pairs = (s) => [...s.matchAll(/\((\d), (\d)\)/g)].map((x) => [+x[1], +x[2]]);
  const L = [...src.matchAll(/\((\d), (\d), \[([^\]]*)\], \[([^\]]*)\]\)/g)].map(([, m, n, S, T]) => ({ m: +m, n: +n, S: pairs(S), T: [...T.matchAll(/\((\d), (\d), (true|false)\)/g)].map(([, r, c, lies]) => [[+r, +c], lies === 'true' ? [+r, +c + 1] : [+r + 1, +c]]) }));
  assert.equal(L.length, 65); for (const { T, ...B } of L) assert.ok(covers(B, T), JSON.stringify(B));
  const id = ({ m, n, S }) => [false, true].flatMap((turn) => { const [a, b, Q] = turn ? [n, m, S.map(([r, c]) => [c, r])] : [m, n, S]; return a > b ? [] : [0, 1, 2, 3].map((k) => `${a}x${b}:${Q.map(([r, c]) => [k % 2 ? a - 1 - r : r, k > 1 ? b - 1 - c : c].join()).sort().join(' ')}`); }).sort()[0];
  const known = new Set(L.map(id)), found = new Set(); assert.equal(known.size, 65);
  const stuck = (len, used) => len < 4 || [...Array(len - 1).keys()].every((k) => used.includes(k) || used.includes(k + 1));
  for (let m = 2; m <= 7; m++) for (let n = m; n <= 7; n++) for (const S of some(left({ m, n }), 3)) if (stuck(m, S.map((p) => p[0])) && stuck(n, S.map((p) => p[1])) && equal({ m, n, S })) found.add(id({ m, n, S }));
  assert.deepEqual([...found].sort(), [...known].sort());
});
test('the figures with steps: each board is covered as the text says', () => {
  const steps = (f) => readFileSync(join(ROOT, `lean/figures/${f}.html`), 'utf8').split('<input ').slice(1), tiles = (s) => [...s.matchAll(/<rect [^>]*rx=/g)].length;
  const rows = steps('dominoes-rows'), back = steps('dominoes-back'); assert.equal(rows.length, 4); assert.equal(tiles(rows[0]), 11); assert.equal(tiles(rows[3]), 17); assert.equal(back.length, 10);
  assert.deepEqual(back.map((s) => +(s.match(/covered by (\d+) dominoes/)?.[1] ?? 0)), back.map(tiles)); assert.equal(tiles(back.at(-1)), (81 - 3) / 2);
  for (const [f, s] of [['domino-rows', rows], ['domino-back', back]]) s.forEach((p, i) => assert.ok(p.includes(`id="${f}${i}"`)));
});
test('the drawings show as many dominoes as they say, and the colours are those of the Lean', () => {
  const rx = (t) => [...of(t).svg.matchAll(/<rect [^>]*rx=/g)].length; assert.equal(isDark([0, 0]), true); assert.equal(isDark([1, 2]), false); assert.equal(near([0, 0], [1, 1]), false); assert.equal(near([0, 0], [0, 2]), false);
  assert.equal(rx('dompair'), 2); assert.equal(rx('domcover'), 9); assert.equal(rx('domiff'), 11); assert.match(of('domcolour').svg, /8 dark, 7 light[\s\S]*6 dark, 6 light/); assert.equal([...of('domeven').svg.matchAll(/class="in"/g)].length, 20); assert.match(of('domfour').svg, /8 dark, 8 light/);
});
test('another claim has another picture, or none', () => {
  no('domboard', 'Finset.range n', 'Finset.range m'); no('dompair', '(r, c + 1)', '(r + 1, c + 1)'); no('domcover', '∃! D', '∃ D'); no('domcover', 'D ⊆ R', 'R ⊆ D'); no('domcolour', '% 2 = 1', '% 3 = 1');
  no('domthree', 'S.card ≤ 3', 'S.card ≤ 4'); no('domthree', '2 ≤ m', '1 ≤ m'); no('domiff', '↔', '→'); no('domeven', 'Even (m * n)', 'Odd (m * n)'); no('domfour', '¬ Covered', 'Covered'); no('domfour', 'S.card = 4', 'S.card = 5');
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(dominoes).sort());
  for (const { n, p, svg: s } of drawn) {
    const where = `card ${n}, ${p.type}`, [, w, h] = s.match(/viewBox="0 0 (\S+) (\S+)"/).map(Number); assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /not in this Lean/, where); assert.doesNotMatch(s, /NaN|undefined|Infinity/, where);
    for (const x of s.match(/<figcaption>([\s\S]*)<\/figcaption>/)[1].split(/(?<=[.?!])\s+/)) assert.ok(x.split(/\s+/).length <= 25, `${where}: ${x}`);
    for (const [, d] of s.matchAll(/ d="([^"]+)"/g)) for (const [, x, y] of d.matchAll(/M(-?[\d.]+) (-?[\d.]+)/g)) assert.ok(+x >= 0 && +x <= w && +y >= 0 && +y <= h, `${where}: a line at ${x}, ${y}`);
    for (const [, x, y, a, b] of s.matchAll(/<rect (?:class="[^"]*" )?x="([^"]+)" y="([^"]+)" width="([^"]+)" height="([^"]+)"/g)) assert.ok(+x >= 0 && +x + +a <= w && +y >= 0 && +y + +b <= h, `${where}: a box at ${x}, ${y}`);
    for (const [, x, y, anchor, cls, t] of s.matchAll(/<text x="([^"]+)" y="([^"]+)" text-anchor="(\w+)"(?: class="(\w+)")?>([^<]*)</g)) { const l = t.length * (cls === 'num' ? 7.4 : 6.8), from = anchor === 'start' ? +x : anchor === 'end' ? +x - l : +x - l / 2; assert.ok(from >= -1 && from + l <= w + 1 && +y >= 10 && +y <= h - 2, `${where}: “${t}” does not fit`); }
  }
});
