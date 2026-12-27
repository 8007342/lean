// node --test scripts/     The pictures about bars on a board: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { GAP, LARGE, MIXED, OUT, OVERLAP, SIX, bars, colour, counts, covered, cut, squares, tiles } from './pictures/bars.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(bars, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), near = (a, b, e = 1e-4) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

const upTo = (n) => Array.from({ length: n }, (_, i) => i);
test('the examples are those of the Lean tests, and each breaks one condition only', () => {
  const s = source('Bars/Attack.lean'), t = source('Bars/Test.lean'); for (const part of ['CanTile 3 2 2', '{flat 2 0 0, upright 2 1 0, upright 2 1 1}', '{flat 2 0 0, flat 2 0 1}', '¬ CanTile 1 3 2', 'colourCount 4 6 6 1 = 10 ∧ colourCount 4 6 6 3 = 8']) assert.ok(s.includes(part), part); for (const [q, n] of [9, 10, 9, 8].entries()) assert.ok(t.includes(`(p.1 + p.2) % 4 = ${q})).card = ${n}`));
  assert.ok(tiles(MIXED, 3, 2, 2)); assert.deepEqual(covered(GAP, 1, 3, 2), { n: [[1, 1, 0]], out: 0 }); assert.deepEqual(covered(OVERLAP, 1, 3, 2), { n: [[1, 2, 1]], out: 0 }); assert.deepEqual(covered(OUT, 1, 3, 2), { n: [[1, 1, 1]], out: 1 }); assert.ok(tiles(OUT, 1, 4, 2));
});
test('by trying everything: small boards can be tiled exactly if k divides a side', () => {
  const can = (a, b, k) => { const on = upTo(a).map(() => Array(b).fill(false)), go = () => { for (const r of upTo(a)) for (const c of upTo(b)) if (!on[r][c]) return [false, true].some((up) => { const q = squares({ up, r, c }, k); if (q.some(([x, y]) => x >= a || y >= b || on[x][y])) return false; for (const [x, y] of q) on[x][y] = true; const yes = go(); for (const [x, y] of q) on[x][y] = false; return yes; }); return true; }; return go(); };
  for (let a = 1; a <= 6; a++) for (let b = 1; b <= 6; b++) for (let k = 1; k <= 7; k++) assert.equal(can(a, b, k), a % k === 0 || b % k === 0, `${a} ${b} ${k}`);
});
test('the colours: 9, 10, 9, 8 on the 6 by 6 board, and each bar has every colour once', () => {
  assert.deepEqual(counts(SIX.a, SIX.b, SIX.k), [9, 10, 9, 8]); for (let k = 1; k < 7; k++) for (const up of [false, true]) for (const r of upTo(4)) for (const c of upTo(4)) assert.equal(new Set(squares({ up, r, c }, k).map(([x, y]) => colour(x, y, k))).size, k);
  assert.ok(of('tones').svg.includes('9, 10, 9 and 8 times')); const painted = [0, 1, 2, 3].map((q) => of('tones').svg.match(new RegExp(`class="t${q}" d="([^"]*)"`))[1].split('M').length - 1); assert.deepEqual(painted, [9, 10, 9, 8]);
});
test('the strips are filled by bars, and in the corner the colours are not equally frequent', () => {
  for (let k = 2; k < 7; k++) for (let a = 1; a < 14; a++) for (let b = 1; b < 14; b++) { if (a % k === 0 || b % k === 0) continue; const { s, t, T } = cut(a, b, k), { n, out } = covered(T, a, b, k); assert.equal(out, 0); n.forEach((row, r) => row.forEach((v, c) => assert.equal(v, r < s && c < t ? 0 : 1))); const m = counts(s, t, k); assert.ok(m[Math.max(s, t) - 1] > m[k - 1]); }
  const { s, t } = cut(LARGE.a, LARGE.b, LARGE.k); assert.deepEqual([s, t, counts(s, t, 4)], [2, 3, [1, 2, 2, 1]]);
});
test('another claim has another picture, or none', () => { no('twobars', 'p.2 < c + k', 'p.2 ≤ c + k'); no('mixture', 'CanTile a b k', 'CanCover a b k'); no('tones', 'k ∣ a ∨ k ∣ b', 'k ∣ a * b'); no('cutoff', '∨', '∧'); no('kept', '∃! B', '∃ B'); });
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(bars).sort());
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
