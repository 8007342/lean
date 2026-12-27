// node --test scripts/     The pictures about the knight's tours: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { FIVE, SIX, TABLE, glue, hasClosed, isClosed, isTour, knight, knightMove, large, parts, squares } from './pictures/knight.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(knight, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type, show) => drawn.findLast((x) => x.p.type === type && (!show || x.p.show === show)), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };


/** All closed tours that start at the first square, or the first one found. */
function search(m, n) { const all = squares(m, n), next = all.map((s) => all.flatMap((t, j) => (knightMove(s, t) ? [j] : []))), used = all.map((_, i) => !i); const go = (i, k) => { if (k === all.length) return next[i].includes(0) && k > 1; for (const j of next[i].filter((x) => !used[x]).sort((a, b) => next[a].filter((x) => !used[x]).length - next[b].filter((x) => !used[x]).length)) { used[j] = true; if (go(j, k + 1)) return true; used[j] = false; } return false; }; return go(0, 1); }

test('the tours of the Lean files are tours, and a list that breaks a rule is none', () => {
  assert.ok(isClosed(6, 6, SIX())); assert.ok(isTour(5, 5, FIVE())); assert.equal(isClosed(5, 5, FIVE()), false); assert.ok(isClosed(6, 5, large('six_five'))); assert.ok(isClosed(8, 9, large('eight_nine'))); assert.throws(() => large('three_three'), /is not in Large.lean/);
  const L = FIVE(); assert.equal(isTour(5, 5, L.slice(1)), false); assert.equal(isTour(5, 5, [...L, L[0]]), false); assert.equal(isTour(5, 4, L), false); assert.equal(isTour(5, 5, [L[1], L[0], ...L.slice(2)]), false);
  assert.ok(isTour(1, 1, [[0, 0]])); assert.equal(isClosed(1, 1, [[0, 0]]), false); assert.equal(isClosed(0, 0, []), false); assert.equal(squares(8, 8).filter((t) => knightMove([0, 0], t)).length, 2);
});
test('the table of part 1 is right on small boards: a program looked for a closed tour on each', () => {
  let n = 0; for (let m = 1; m <= 6; m++) for (let k = m; m * k <= 30; k++) { if (m * k % 2) continue; n++; assert.equal(search(m, k), hasClosed(m, k), `${m} by ${k}`); } assert.ok(n > 25, String(n));
  assert.deepEqual([[3, 8], [3, 10], [4, 12], [5, 5], [5, 6], [6, 6], [1, 1]].map(([m, k]) => hasClosed(m, k)), [false, true, false, false, true, true, false]); const s = of('whichboards').svg; assert.equal([...s.matchAll(/class="hit"/g)].length, [...s.matchAll(/class="dot"/g)].length); assert.equal([...s.matchAll(/<rect /g)].length, 12 + 11 + 10 + 9 + 8 + 7); assert.equal(TABLE.rows, 6);
});
test('two closed tours become one, and only the four ends change', () => {
  for (const [m, a, b] of [[6, 'six_five', 'six_eight'], [8, 'eight_seven', 'eight_five'], [10, 'ten_nine', 'ten_nine']]) { const A = large(a), B = large(b), p = A.length / m, q = B.length / m, g = glue(m, p, q, A, B); assert.ok(isClosed(m, p + q, g.T)); for (const [s, t] of [...g.into, ...g.out]) assert.ok(knightMove(s, t)); assert.ok(g.into.every(([s, t]) => s[1] < p && t[1] >= p)); }
  assert.throws(() => glue(6, 6, 6, SIX().toReversed().slice(1), SIX()), /step at the border|closed tour/);
});
test('without two squares, 3 by 4 and 3 by 6 fall into three pieces', () => {
  assert.deepEqual(parts(3, 4, [[0, 1], [2, 1]]).map((p) => p.length), [1, 3, 6]); assert.deepEqual(parts(3, 6, [[0, 2], [2, 2]]).map((p) => p.length), [1, 1, 14]); assert.equal(parts(6, 6, [[0, 1], [2, 1]]).length <= 2, true); assert.match(of('pieces').svg, /3 pieces/);
});
test('another claim has another picture, or none', () => { no('jumps', '= 2', '= 3'); no('opentour', 'L.count (r, c) = 1', 'L.count (r, c) ≤ 1'); no('looptour', 'KnightMove last first', 'last = first'); no('whichboards', 'm = 4', 'm = 5'); no('pieces', 'n = 8', 'n = 10'); no('gluing', '5 ≤ m', '4 ≤ m'); no('tourends', 'Even', 'Odd'); });
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(knight).sort());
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
