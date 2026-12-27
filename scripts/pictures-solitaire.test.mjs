// node --test scripts/     The pictures about peg solitaire: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { but, colour, ends, english, french, games, has, inLine, jump, play, solitaire, starts } from './pictures/solitaire.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(solitaire, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type, show) => drawn.find((x) => x.p.type === type && (!show || x.p.show === show)), M = [3, 3], count = (s, re) => [...s.matchAll(re)].length;
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };
const turns = [(h) => h, ([r, c]) => [6 - r, c], ([r, c]) => [c, r], ([r, c]) => [r, 6 - c], ([r, c]) => [6 - r, 6 - c], ([r, c]) => [6 - c, r], ([r, c]) => [c, 6 - r], ([r, c]) => [6 - c, 6 - r]];

test('the boards, and the rules of a jump', () => {
  assert.equal(english.length, 33); assert.equal(french.length, 37); assert.deepEqual([0, 1, 2, 3, 4, 5, 6].map((r) => french.filter((h) => h[0] === r).length), [3, 5, 7, 7, 7, 5, 3]);
  const P = but(english, M), ok = (...j) => jump(english, P, ...j) !== null; assert.equal(ok([3, 1], [3, 2], M), true); assert.equal(jump(english, P, [3, 1], [3, 2], M).length, 31);
  assert.equal(ok([1, 1], [2, 2], M), false); assert.equal(ok([0, 2], [1, 2], [2, 2]), false); assert.equal(ok([3, 2], [3, 3], [3, 4]), false); assert.equal(ok([2, 2], [1, 2], [0, 2]), false); assert.equal(ok([3, 5], [3, 6], [3, 7]), false); assert.equal(inLine([0, 0], [0, 1], [0, 3]), false);
});
test('all 31 written games follow the rules, and with turned boards they give every pair that the claim allows', () => {
  for (const [B, def, n, jumps, pairs] of [[english, 'englishGames', 21, 31, 125], [french, 'frenchGames', 10, 35, 64]]) {
    const G = games(def), on = B === english ? ends.english : ends.french, found = new Set(); assert.equal(G.length, n);
    for (const g of G) { const out = play(B, g); assert.equal(g.jumps.length, jumps); assert.deepEqual(out.at(-1), [g.q]); for (const f of turns) found.add(`${f(g.s)} ${f(g.q)}`); }
    const all = B.flatMap((s) => B.filter((q) => on(s, q)).map((q) => `${s} ${q}`)); assert.equal(all.length, pairs); assert.deepEqual([...found].sort(), all.sort());
  }
  assert.equal(french.filter(starts).length, 16); assert.ok(french.every((s) => !ends.french(s, s))); assert.ok(english.every((s) => ends.english(s, s)));
});
test('the colours allow exactly what the claim allows, for every first hole', () => {
  const odd = (B, k) => [0, 1, 2].map((i) => B.filter((h) => colour(k, h) === i).length % 2), alike = (a, b) => (a[0] ^ a[1]) === (b[0] ^ b[1]) && (a[1] ^ a[2]) === (b[1] ^ b[2]);
  for (const [B, on] of [[english, ends.english], [french, ends.french]]) for (const s of B) for (const q of B) assert.equal([1, 2].every((k) => alike(odd(but(B, s), k), odd([q], k))), on(s, q), `${s} ${q}`);
  assert.deepEqual([1, 2].flatMap((k) => [0, 1, 2].map((i) => but(french, M).filter((h) => colour(k, h) === i).length)), [12, 12, 12, 12, 12, 12]);
});
test('the drawings have as many holes, pegs and boards as the claim says', () => {
  const s = (t, show) => of(t, show).svg, HIT = /class="hit"/g, DOT = /h0/g, OFF = /a[\d. ]+0 1 1/g; assert.equal(count(s('pboard', 'english'), OFF), 33); assert.equal(count(s('pboard', 'french'), OFF), 37); assert.equal(count(s('pboard', 'french'), HIT), 4);
  assert.equal(count(s('pfive'), HIT), 5); assert.equal(count(s('psixteen'), HIT), 16); assert.equal(count(s('pany'), DOT), 4); assert.equal(count(s('pfrench'), DOT), 4); assert.equal(count(s('pjump'), DOT), 32 + 31); assert.equal(count(s('pwhole'), /<svg /g), 32); assert.equal(count(s('preach'), /<svg /g), 4);
  assert.equal(count(s('pwhole').split('<svg ').at(-1), DOT), 1);
});
test('the figure with Back and Next has the same game, one radio button for each board, and buttons that lead to the boards beside it', () => {
  const f = readFileSync(join(ROOT, 'lean/figures/peg-solitaire-game.html'), 'utf8'), g = games('englishGames').find((x) => has([x.s], M) && has([x.q], M)), parts = f.split('<input ').slice(1), name = ([r, c]) => `(${r}, ${c})`; assert.equal(parts.length, 32);
  parts.forEach((p, i) => { assert.ok(p.includes(`id="pegs${i}"`)); assert.equal(p.includes(' checked'), i === 0); const to = [...p.matchAll(/for="pegs(\d+)">(\w+)</g)].map((m) => [m[2], +m[1]]); assert.deepEqual(to, [...(i ? [['Back', i - 1]] : []), i < 31 ? ['Next', i + 1] : ['Again', 0]]); if (i) assert.ok(p.includes(`Jump ${i} of 31: from ${name(g.jumps[i - 1][0])} over ${name(g.jumps[i - 1][1])} to ${name(g.jumps[i - 1][2])}.`)); });
});
test('another claim has another picture, or none', () => {
  no('pline', 'a.2 + 1', 'a.2 + 2'); no('pjump', '.erase b', ''); no('preach', 'start : Reach B P P', 'start : Reach B P B'); no('pwhole', 'B.erase s', 'B'); no('pfive', '(0, 3)', '(0, 2)'); no('pthree', '¬ ∃ q', '∃ q'); no('pany', 's.1 % 3', 's.1 % 2'); no('psixteen', '3 ∣ s.1', '2 ∣ s.1'); no('pfrench', 's.1 + q.1', 's.1 + 1');
  for (const show of ['english', 'french']) { const x = of('pboard', show); assert.throws(() => cardPicture({ ...x.p, show: show === 'english' ? 'french' : 'english' }, x.text), /not in this Lean/); }
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(solitaire).sort());
  for (const { id, n, p, svg } of drawn) {
    const where = `${id}, card ${n}, ${p.type}`, [, w, h] = svg.match(/viewBox="0 0 (\S+) (\S+)"/).map(Number); assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /not in this Lean/, where); assert.doesNotMatch(svg, /NaN|undefined|Infinity/, where);
    for (const s of svg.match(/<figcaption>([\s\S]*)<\/figcaption>/)[1].split(/(?<=[.?!])\s+/)) assert.ok(s.split(/\s+/).length <= 25, `${where}: ${s}`);
    for (const [, d] of svg.matchAll(/ d="([^"]+)"/g)) for (const [, x, y] of d.matchAll(/[ML](-?[\d.]+) (-?[\d.]+)/g)) assert.ok(+x >= 0 && +x <= w && +y >= 0 && +y <= h, `${where}: a line at ${x}, ${y}`);
    for (const [, x, y, r] of svg.matchAll(/<circle class="[^"]*" cx="([^"]+)" cy="([^"]+)" r="([^"]+)"/g)) assert.ok(+x - r >= 0 && +x + +r <= w && +y - r >= 0 && +y + +r <= h, `${where}: a circle at ${x}, ${y}`);
    for (const [, x, y, anchor, cls, s] of svg.matchAll(/<text x="([^"]+)" y="([^"]+)" text-anchor="(\w+)"(?: class="(\w+)")?>([^<]*)</g)) {
      const l = s.length * (cls === 'num' ? 7.4 : 6.8), from = anchor === 'start' ? +x : anchor === 'end' ? +x - l : +x - l / 2; assert.ok(from >= -1 && from + l <= w + 1 && +y >= 10 && +y <= h - 2, `${where}: “${s}” does not fit`);
    }
  }
});
