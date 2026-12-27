// node --test scripts/     The pictures about the L-shaped tiles: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { TABLE, always, covers, isL, ltiles, quarters, search, squares, written } from './pictures/ltiles.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(ltiles, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type, show) => drawn.findLast((x) => x.p.type === type && (!show || x.p.show === show)), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };



test('a covering needs L-shaped tiles, on the board, off the missing square, without overlap and without a gap', () => {
  const T = written('four'); assert.ok(covers(4, 4, [1, 2], T)); assert.ok(covers(5, 5, [0, 0], written('five'))); assert.equal(covers(4, 4, [1, 1], T), false); assert.equal(covers(4, 4, [1, 2], T.slice(1)), false); assert.equal(covers(4, 4, [1, 2], [...T, T[0]]), false);
  assert.equal(isL([[0, 0], [0, 1], [0, 2]]), false); assert.equal(isL([[0, 0], [0, 1]]), false); assert.equal(isL([[0, 0], [1, 1], [2, 2]]), false); assert.ok(covers(1, 1, [0, 0], [])); assert.equal(covers(2, 2, [0, 0], [[[0, 1], [1, 1], [1, 2]]]), false);
});
test('cutting into quarters covers every board with the side 1, 2, 4, 8 or 16, for every missing square', () => {
  for (const k of [1, 2, 4, 8, 16]) for (const h of squares(k, k)) assert.ok(covers(k, k, h, quarters(k, h)), `${k}: ${h}`); assert.equal(quarters(8, [2, 5]).length, 21);
});
test('the table of part 1 is right on small boards: a program tried every missing square', () => {
  let n = 0; for (let m = 2; m <= 7; m++) for (let k = m; m * k <= 52; k++) { if ((m * k) % 3 !== 1) { assert.equal(always(m, k), false); continue; } n++; assert.equal(squares(m, k).every((h) => { const T = search(m, k, h); assert.ok(!T || covers(m, k, h, T)); return T; }), always(m, k), `${m} by ${k}`); } assert.ok(n > 15, String(n));
  assert.equal(squares(5, 5).filter((h) => search(5, 5, h)).length, 9); assert.equal(search(1, 4, [0, 0]), null); const s = of('ltable').svg, boxes = [...s.matchAll(/<rect class="(\w+)"/g)].map((x) => x[1]); assert.equal(boxes.length, 12 + 11 + 10 + 9 + 8 + 7 + 6); assert.equal(boxes.filter((x) => x === 'hit').length, [...s.matchAll(/class="dot"/g)].length); assert.equal(TABLE.from, 2);
});
test('the drawings have as many tiles as squares ask for, and one of them is the tile in the middle', () => {
  const tiles = (s, cls) => [...s.matchAll(new RegExp(`<path class="${cls}" d="M[^"]*Z"`, 'g'))].length; assert.equal(tiles(of('lturns').svg, 'in'), 4); assert.equal(tiles(of('ltiling').svg, 'in'), 5); assert.equal(tiles(of('lholes').svg, 'in'), 80); assert.equal(tiles(of('lfive').svg, 'in'), 8); assert.equal(tiles(of('lquarters').svg, 'in'), 20); assert.equal(tiles(of('lquarters').svg, 'hit'), 1);
});
test('another claim has another picture, or none', () => { no('lblock', 'c + 1', 'c + 2'); no('lturns', 'erase', 'insert'); no('ltiling', '∃!', '∃'); no('lholes', '∀ r < m', '∃ r < m'); no('ltable', '% 3 = 1', '% 3 = 2'); no('lfive', 'm ≠ 5', 'm ≠ 7'); no('lquarters', '2 ^ n', '3 ^ n'); });
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(ltiles).sort());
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
