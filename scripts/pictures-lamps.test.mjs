// node --test scripts/     The pictures about Lights Out and about bricks: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { bricks, cells, fills, harmonic, isTurn, match, perms, rows, search, strips } from './pictures/bricks.mjs';
import { GRAPH, PAIRS, allOut, changes, even, lamps, litIn, near, patterns, places, play, press, solve, times } from './pictures/lamps.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const mine = { ...lamps, ...bricks }, drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(mine, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type, show) => drawn.find((x) => x.p.type === type && (!show || x.p.show === show)), count = (s, re) => [...s.matchAll(re)].length, svg = (t, show) => of(t, show).svg, HIT = /class="hit"/g;
const no = (type, from, to, show) => { const x = of(type, show); assert.ok(x.text.replace(/\s+/g, ' ').includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replace(/\s+/g, ' ').replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

test('one press changes a lamp and its neighbours, a second one undoes it, and the order does not matter', () => {
  assert.deepEqual([[0, 0], [0, 2], [2, 2]].map((v) => press(5, [], v).length), [3, 4, 5]); assert.equal(near([0, 0], [1, 1]), false); assert.equal(near([0, 4], [1, 0]), false);
  for (const v of places(4)) for (const w of places(4)) { assert.deepEqual(play(4, [[0, 1]], [v, v]), [[0, 1]]); assert.deepEqual(play(4, [[0, 1]], [v, w]), play(4, [[0, 1]], [w, v])); }
});
test('the sets in the Lean are quiet, and on 3 and 4 rows they decide every position', () => {
  assert.deepEqual(patterns(4).map((q) => q.length), [8, 8, 8, 8]); assert.deepEqual(patterns(5).map((q) => q.length), [16, 12]);
  for (const n of [4, 5]) for (const q of patterns(n)) { assert.deepEqual(play(n, [], q), []); for (const v of places(n)) assert.equal(litIn(press(n, [], v), q) % 2, 0); }
  // Every position that the presses reach from the dark board: they are as many as the claim says.
  const reach = (n) => { const bit = new Map(places(n).map((p, i) => [String(p), 1 << i])), moves = places(n).map((v) => press(n, [], v).reduce((s, p) => s | bit.get(String(p)), 0)), seen = new Set([0]); for (const m of moves) for (const s of [...seen]) seen.add(s ^ m); return seen; };
  assert.equal(reach(3).size, 512); const four = reach(4); assert.equal(four.size, 4096);
  const P = places(4), Q = patterns(4).map((q) => P.reduce((s, p, i) => s | (q.some((x) => String(x) === String(p)) ? 1 << i : 0), 0)), odd = (x) => { let k = 0; for (; x; x &= x - 1) k++; return k % 2; };
  for (let b = 0; b < 65536; b++) if (four.has(b) !== Q.every((q) => !odd(b & q))) assert.fail(String(b));
});
test('on 5 rows the rule and the search for presses agree, for every single lamp and every pair', () => {
  const Q = patterns(5), L = places(5); let single = 0;
  L.forEach((p, i) => { const s = solve(5, [p]); assert.equal(!!s, even([p], Q)); single += !!s; for (const q of L.slice(i + 1)) assert.equal(!!solve(5, [p, q]), even([p, q], Q)); });
  assert.equal(single, 5); assert.ok(places(4).every((p) => !solve(4, [p]))); assert.equal(solve(5, L).length, 15); assert.deepEqual(solve(3, places(3)).map(String).sort(), ['0,0', '0,2', '1,1', '2,0', '2,2']);
  for (const n of [4, 5]) assert.ok(even(PAIRS[n][0], patterns(n)) && solve(n, PAIRS[n][0]));
});
test('the graph: its lamps all change an odd number of times', () => {
  assert.ok(times(allOut()).every((k) => k % 2 === 1)); for (const v of GRAPH.at.keys()) for (const w of changes(v)) assert.ok(changes(w).includes(v));
});
test('bricks: the turns, the chain and the multiples', () => {
  assert.equal(perms(3).length, 6); assert.equal(isTurn([1, 2, 4], [4, 1, 2]), true); assert.equal(isTurn([1, 2, 4], [4, 4, 1]), false);
  assert.deepEqual([[1, 2, 4], [2, 6, 12], [1, 2, 3], [4, 6]].map(harmonic), [true, true, false, false]); assert.equal(!!match([1, 2, 4], [6, 6, 6]), false); assert.equal(!!match([1, 2, 4], [3, 4, 4]), true);
  assert.equal(!!match([2, 2], [4, 3]), false); assert.equal(fills([2, 3], [5, 6], strips(2, 3)), true); assert.equal(fills([2, 3], [5, 6], strips(2, 3).slice(1)), false); assert.equal(fills([2, 3], [6, 6], strips(2, 3)), false);
  assert.equal(fills([2, 2], [2, 3], [{ p: [0, 0], s: [2, 2] }, { p: [0, 1], s: [2, 2] }]), false); assert.equal(cells({ p: [1, 1], s: [2, 3] }).length, 6); assert.equal(rows([2, 3], [4, 9]).length, 6);
});
test('in the plane, small bricks and small boxes: the claim and a search in every way agree', () => {
  for (let u = 1; u <= 4; u++) for (let v = u; v <= 5; v++) { let other = 0; for (let r = 1; r <= 9; r++) for (let c = 1; c <= 9; c++) { const f = !!search([u, v], [r, c]), m = !!match([u, v], [r, c]); assert.ok(f || !m); other += f && !m; } if (harmonic([u, v])) assert.equal(other, 0, `${u} by ${v}`);
    else { const A = [u + v, u * v]; assert.ok(fills([u, v], A, strips(u, v)) && !match([u, v], A), `${u} by ${v}`); } }
  // The four colours of the cube, and a brick in all its turns
  const tone = (C) => [0, 1, 2, 3].map((i) => C.filter((x) => (x[0] + x[1] + x[2]) % 4 === i).length); assert.deepEqual(tone(cells({ p: [0, 0, 0], s: [6, 6, 6] })), [53, 55, 55, 53]);
  for (const s of perms(3)) for (const k of [0, 1, 2, 3]) assert.deepEqual(tone(cells({ p: [k, 0, 0], s: s.map((j) => [1, 2, 4][j]) })), [2, 2, 2, 2]);
});
test('the drawings have as many lamps, sets and bricks as they say', () => {
  assert.equal(count(svg('lampsets', '4'), /class="in"/g), 32); assert.equal(count(svg('lampsets', '5'), /class="in"/g), 28); assert.equal(count(svg('lampboard'), HIT), 2 + 3 + 4); assert.equal(count(svg('lampall'), HIT), 7); assert.equal(count(svg('lampcount'), HIT), 2);
  assert.equal(count(svg('lampthree'), HIT), 1 + 3 + 9); assert.equal(count(svg('lampoff').split('<svg ').at(-1), HIT), 0); assert.match(svg('lampeven'), /: even[\s\S]*: odd/); assert.equal(count(svg('lampdrawn'), />1</g), 8);
  for (const n of ['4', '5']) { const [a, b] = svg('lamprule', n).split('has changed'); assert.doesNotMatch(a.split('<svg')[1], /, odd/); assert.match(b, /, odd/); } assert.equal(count(svg('brickfill'), HIT), 3); assert.equal(count(svg('brickfill'), /class="in"/g), 2);
  const f = readFileSync(join(ROOT, 'lean/figures/lights-out-game.html'), 'utf8').split('<input ').slice(1); assert.equal(f.length, 16); let b = places(5);
  f.forEach((p, i) => { const at = p.match(/on the lamp \((\d), (\d)\)/); if (i) b = press(5, b, [+at[1], +at[2]]); assert.ok(p.includes(`id="lamps${i}"`)); assert.ok(p.includes(`<br>${b.length} ${b.length === 1 ? 'lamp' : 'lamps'} lit`)); }); assert.equal(b.length, 0);
});
test('another claim has another picture, or none', () => {
  no('lamppress', 'w = v ∨ G.Adj v w', 'G.Adj v w'); no('lampoff', '= fun _ => false', '= b'); no('lampboard', 'p.2.val + 1', 'p.2.val + 2'); no('lampeven', 'Even', 'Odd'); no('lampall', 'fun _ => true', 'fun _ => false'); no('lampthree', 'board 3', 'board 2'); no('lamprule', '↔', '→', '4'); no('lampcount', '4096', '4095');
  const x = of('lampsets', '4'); assert.throws(() => cardPicture({ ...x.p, show: '5' }, x.text), /not in this Lean/); assert.throws(() => cardPicture(x.p, x.text.replace('[0, 1, 1, 1]', '[1, 1, 1, 1]')), /a set must change nothing/);
  no('brickturned', 'a (σ i)', 'a i'); no('brickfill', '∃! B', '∃ B'); no('brickrows', '∃ σ', '∀ σ'); no('brickchain', '∨', '∧'); no('bricksides', '0 < a i', '0 ≤ a i'); no('brickboth', '(Harmonic a ↔ ∀', '(Harmonic a → ∀'); no('brickcube', '(Fills a A ↔', '(Fills a A →'); no('bricksome', '¬ IsMultiple a A', 'IsMultiple a A');
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(mine).sort());
  for (const { id, n, p, svg: s } of drawn) {
    const where = `${id}, card ${n}, ${p.type}`, [, w, h] = s.match(/viewBox="0 0 (\S+) (\S+)"/).map(Number); assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /not in this Lean/, where); assert.doesNotMatch(s, /NaN|undefined|Infinity/, where);
    for (const x of s.match(/<figcaption>([\s\S]*)<\/figcaption>/)[1].split(/(?<=[.?!])\s+/)) assert.ok(x.split(/\s+/).length <= 25, `${where}: ${x}`);
    for (const [, d] of s.matchAll(/ d="([^"]+)"/g)) for (const [, x, y] of d.matchAll(/[ML](-?[\d.]+) (-?[\d.]+)/g)) assert.ok(+x >= 0 && +x <= w && +y >= 0 && +y <= h, `${where}: a line at ${x}, ${y}`);
    for (const [, x, y, a, b] of s.matchAll(/<rect class="[^"]*" x="([^"]+)" y="([^"]+)" width="([^"]+)" height="([^"]+)"/g)) assert.ok(+x >= 0 && +x + +a <= w && +y >= 0 && +y + +b <= h, `${where}: a box at ${x}, ${y}`);
    for (const [, x, y, anchor, cls, t] of s.matchAll(/<text x="([^"]+)" y="([^"]+)" text-anchor="(\w+)"(?: class="(\w+)")?>([^<]*)</g)) {
      const l = t.length * (cls === 'num' ? 7.4 : 6.8), from = anchor === 'start' ? +x : anchor === 'end' ? +x - l : +x - l / 2; assert.ok(from >= -1 && from + l <= w + 1 && +y >= 10 && +y <= h - 2, `${where}: “${t}” does not fit`);
    }
  }
});
