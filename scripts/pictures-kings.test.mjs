// node --test scripts/     The pictures about the kings of a league: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { NAMES, TEAMS, beaten, between, chain, isChampion, isKing, isLeague, kings, league } from './pictures/kings.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(kings, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type, show) => drawn.findLast((x) => x.p.type === type && (!show || x.p.show === show)), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

const on = (pairs) => (a, b) => pairs.some(([x, y]) => x === a && y === b), all = (n, look) => { const teams = [...Array(n).keys()], two = teams.flatMap((a) => teams.filter((b) => a < b).map((b) => [a, b])); for (let bits = 0; bits < 1 << two.length; bits++) look(teams, on(two.map(([a, b], i) => (bits >> i & 1 ? [a, b] : [b, a])))); };

test('the two leagues are those of Attack.lean, and their kings are those that Lean has proved', () => {
  const s = source('Kings/Attack.lean'), four = league('four'), champ = league('champ'); assert.deepEqual(four, [[0, 1], [0, 2], [1, 2], [1, 3], [2, 3], [3, 0]]); assert.deepEqual(champ, [[0, 1], [0, 2], [0, 3], [1, 2], [2, 3], [3, 1]]); assert.throws(() => league('five'), /no “five”/);
  assert.ok(s.includes('IsKing four k ↔ k ≠ 2')); assert.deepEqual(TEAMS.filter((k) => isKing(TEAMS, on(four), k)), [0, 1, 3]); assert.ok(s.includes('IsKing champ k ↔ k = 0')); assert.deepEqual(TEAMS.filter((k) => isKing(TEAMS, on(champ), k)), [0]);
  assert.ok(s.includes('wins four 3 = 1 ∧ wins four 0 = 2')); assert.ok(s.includes('wins four 2 = 1')); assert.deepEqual(TEAMS.map((a) => beaten(TEAMS, on(four), a).length), [2, 2, 1, 1]); assert.equal(TEAMS.some((c) => isChampion(TEAMS, on(four), c)), false); assert.equal(NAMES.length, 4);
});
test('the four parts of the claim hold in every league with one to five teams, and in no such league are there exactly two kings', () => {
  let leagues = 0; for (let n = 1; n <= 5; n++) all(n, (teams, beats) => {
    leagues++; assert.ok(isLeague(teams, beats)); const k = teams.filter((t) => isKing(teams, beats, t)), wins = teams.map((t) => beaten(teams, beats, t).length), c = teams.filter((t) => isChampion(teams, beats, t)); assert.ok(k.length > 0 && k.length !== 2);
    for (const t of teams) if (wins[t] === Math.max(...wins)) assert.ok(k.includes(t)); if (c.length) assert.deepEqual(k, c); else assert.ok(k.length >= 3);
  }); assert.equal(leagues, 1 + 2 + 8 + 64 + 1024);
  const none = () => false; assert.equal(isLeague([0, 1], none), false); assert.equal(isKing([0, 1], none, 0), false);
});
test('three different kings are found in the way of the proof, in every league of four teams without a champion', () => {
  let n = 0; all(4, (teams, beats) => { if (teams.some((c) => isChampion(teams, beats, c))) return; n++; const found = chain(teams.flatMap((a) => beaten(teams, beats, a).map((b) => [a, b]))).map((x) => x.king); assert.equal(new Set(found).size, 3); assert.ok(found.every((t) => isKing(teams, beats, t))); assert.ok(beats(found[1], found[0]) && beats(found[2], found[1])); });
  assert.equal(n, 32); assert.deepEqual(chain(league('four')).map((x) => [x.from, x.king]), [[[0, 1, 2, 3], 0], [[3], 3], [[1, 2], 1]]); assert.throws(() => chain(league('champ')), /no champion/); assert.match(of('nextking').svg, /x = A<[\s\S]*y = D<[\s\S]*z = B</);
});
test('the drawings show the kings in yellow, the wins as numbers, and each game once', () => {
  const discs = (s) => [...s.matchAll(/<circle class="(\w+)"[^>]*\/><text[^>]*>(\w)</g)].map((m) => [m[2], m[1]]);
  assert.deepEqual(discs(of('crowns').svg), [['A', 'hit'], ['B', 'hit'], ['C', 'pt'], ['D', 'hit']]); assert.match(of('crowns').svg, /D: 1 win, a king/); assert.match(of('crowns').svg, /C: 1 win, no king/); assert.deepEqual(discs(of('champion', 'only').svg).filter((x) => x[1] === 'hit'), [['A', 'hit']]);
  const table = of('games', 'pairs').svg, wins = of('games', 'wins').svg; assert.equal([...table.matchAll(/>won</g)].length, 6); assert.equal([...table.matchAll(/>lost</g)].length, 6); assert.match(wins, /A beat B and C: 2 wins/); assert.match(wins, /D beat A: 1 win</);
  assert.deepEqual(between(TEAMS, on(league('four')), 3, 1), [0]); assert.deepEqual(between(TEAMS, on(league('four')), 3, 2), [0]); assert.equal([...of('twoways').svg.matchAll(/>two steps</g)].length, 2);
});
test('another claim has another picture, or none', () => { no('twoways', 'beats m t', 'beats t m'); no('crowns', 'wins beats t ≤ wins beats k', 'wins beats k ≤ wins beats t'); no('without', '[Finite Team]', '[Infinite Team]'); no('nextking', 'z ≠ x', 'z = x'); no('champion', 'k = c', 'k ≠ c'); const x = of('games', 'pairs'); assert.throws(() => cardPicture(x.p, x.text.replace('a ≠ b →', '')), /not in this Lean/); assert.throws(() => cardPicture({ type: 'games', show: 'all' }, x.text), /show must be/); });
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(kings).sort());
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
