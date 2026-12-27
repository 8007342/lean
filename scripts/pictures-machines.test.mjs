// node --test scripts/     The pictures about decision problems, machines and certificates: what they compute, what they refuse, and that they fit.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { divides, firstBit, machines, solved } from './pictures/machines.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => (c.picture && Object.hasOwn(machines, c.picture.type) ? [{ id: t.id, n: i + 1, p: c.picture, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }] : [])); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.find((x) => x.p.type === type), again = (type, change) => () => cardPicture({ ...of(type).p, ...change }, of(type).text);

test('the example questions have the answers that are drawn', () => {
  assert.deepEqual(['1', '10', '01', '0', ''].map(firstBit), [true, true, false, false, false]);
  assert.deepEqual([2, 3, 4, 5, 14].map((w) => divides(15, w)), [false, true, false, true, false]); assert.equal(divides(15, 1) || divides(15, 15), false);
  const q = of('questions'); assert.equal((q.svg.match(/>yes</g) ?? []).length, q.p.strings.filter(firstBit).length); assert.throws(again('questions', { strings: ['1', '10'] }), /one with no/); assert.throws(again('questions', { strings: ['1', '2'] }), /not a string of the bits/);
  assert.match(of('divisors').svg, /accepts 3 and 5\./); assert.throws(again('divisors', { no: 9 }), /9 must have none/); assert.throws(again('divisors', { yes: 7 }), /7 must have a divisor/);
});
test('the numbers of steps are n² and 2ⁿ', () => {
  const svg = cardPicture({ type: 'growth', sizes: [10, 20, 40] }, of('growth').text);
  for (const s of ['100', '1 024', '400', 'about 1 million', '1 600', 'about 1 trillion']) assert.ok(svg.includes(`>${s}<`), s); assert.throws(again('growth', { sizes: [20, 10] }), /rising/);
});
test('the filled Sudoku is a solution of the puzzle, else the build stops', () => {
  const g = (s) => s.split(' ').map((r) => [...r].map(Number)), { puzzle, filled } = of('sudoku').p;
  assert.equal(solved(g(filled)), true); assert.equal(solved(g('1234 2341 3412 4123')), false, 'rows and columns are right, the boxes are not');
  assert.throws(again('sudoku', { filled: '1234 2341 3412 4123' }), /not a solution/); assert.throws(again('sudoku', { puzzle: puzzle.replace('4', '3') }), /changes a number/); assert.throws(again('sudoku', { puzzle: filled }), /no empty place/);
});
test('the limit for w is 2n, and the lengths are called right', () => { const m = of('limit').svg; assert.match(m, /p\(4\) is 8\. A w of 0 bits is allowed\. A w of 5 bits is allowed\. A w of 8 bits is allowed\. A w of 10 bits is too long\./); assert.throws(again('limit', { lengths: [1, 2] }), /one that is not/); assert.throws(again('serve', { strings: ['1'] }), /three strings/); });
test('the length of a pair is the sum of the lengths', () => { assert.match(cardPicture({ type: 'pairing', x: '1011', w: '010' }, of('pairing').text), /4 \+ 3 = 7/); assert.throws(again('pairing', { w: '' }), /one bit or more/); });
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(machines).sort(), 'every type is on a card');
  for (const { id, n, p, svg } of drawn) {
    const where = `${id}, card ${n}, ${p.type}`, [, w, h] = svg.match(/viewBox="0 0 (\S+) (\S+)"/).map(Number); assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /not in this Lean/, where); assert.doesNotMatch(svg, /NaN|undefined/, where);
    for (const [, x, y, a, wide] of svg.matchAll(/<rect class="[^"]*" x="([^"]+)" y="([^"]+)" width="([^"]+)" height="([^"]+)"/g)) assert.ok(+x >= 0 && +x + +a <= w && +y >= 0 && +y + +wide <= h, `${where}: a box at ${x}, ${y}`);
    for (const [, x, y, anchor, cls, s] of svg.matchAll(/<text x="([^"]+)" y="([^"]+)" text-anchor="(\w+)"(?: class="(\w+)")?>([^<]*)</g)) {
      const l = s.length * (cls === 'num' ? 7.4 : 6.8), from = anchor === 'start' ? +x : anchor === 'end' ? +x - l : +x - l / 2; assert.ok(from >= -1 && from + l <= w + 1 && +y <= h - 2, `${where}: “${s}” does not fit`);
    }
  }
});
