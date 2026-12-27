// node --test scripts/     The pictures about Conway's soldiers: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { DIRECTIONS, G, TARGET, game, play, soldiers, steps, weight } from './pictures/soldiers.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(soldiers, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), near = (a, b, e = 1e-4) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

test('the game with 20 pegs is that of Moves.lean: 19 moves by the rules, and one peg is left, on (0, 4)', () => {
  const { army, moves, boards } = game('twenty'); assert.equal(army.length, 20); assert.equal(new Set(army.map(String)).size, 20); assert.ok(army.every(([, y]) => y <= 0)); assert.equal(moves.length, 19);
  // Played again here, with a set and without play(): the three conditions of `Jump`, one by one.
  const on = new Set(army.map(String)); for (const [i, [x, y, dx, dy]] of moves.entries()) { assert.equal(Math.abs(dx) + Math.abs(dy), 1); const [a, b, c] = [0, 1, 2].map((k) => String([x + k * dx, y + k * dy])); assert.ok(on.has(a) && on.has(b) && !on.has(c), `move ${i + 1}`); on.delete(a); on.delete(b); on.add(c); assert.deepEqual(boards[i + 1].map(String).sort(), [...on].sort()); }
  assert.deepEqual([...on], ['0,4']); const s = source('Soldiers/Moves.lean'); assert.ok(s.includes('canReach_of_run twenty nineteenMoves (0, 4)')); assert.ok(s.includes(`def twenty : Finset (ℤ × ℤ) := {${army.map(([x, y]) => `(${x}, ${y})`).join(', ')}}`)); assert.ok(s.includes(`[${moves.map((m) => `(${m.join(', ')})`).join(', ')}]`));
});
test('the smaller games of Moves.lean end on their rows too', () => { for (const [name, n, row] of [['row_one', 2, 1], ['row_two', 4, 2], ['row_three', 8, 3]]) { const { army, boards } = game(name); assert.equal(army.length, n); assert.ok(army.every(([, y]) => y <= 0)); assert.deepEqual(boards.at(-1), [[0, row]]); } });
test('what is no move: over an empty square, onto a peg, two steps, slantwise', () => { assert.deepEqual(DIRECTIONS, [[1, 0], [-1, 0], [0, 1], [0, -1]]); const A = [[0, 0], [1, 0]]; assert.deepEqual(play(A, [0, 0, 1, 0]), [[2, 0]]); for (const [B, m] of [[[[0, 0]], [0, 0, 1, 0]], [[...A, [2, 0]], [0, 0, 1, 0]], [A, [5, 5, 1, 0]], [[[0, 0], [1, 1]], [0, 0, 1, 1]], [[[0, 0], [2, 0]], [0, 0, 2, 0]]]) assert.equal(play(B, m), null); });
test('the strip has the start and a board after each move, and says each move in words', () => {
  const { boards, moves } = game('twenty'), s = of('game').svg, labels = [...s.matchAll(/<svg [^>]*aria-label="([^"]*)"/g)].map((m) => m[1]), shown = [...s.matchAll(/class="pegs" d="([^"]*)"/g)].map((m) => m[1].split('M').length - 1), rings = [...s.matchAll(/class="hit"/g)].length; assert.equal(labels.length, 20); assert.equal(rings, 19);
  assert.deepEqual(shown.map((n, i) => n + (i ? 1 : 0)), boards.map((b) => b.length)); assert.equal(labels[1], 'Move 1: from (0, −1) over (0, 0) to (0, 1). 19 pegs left.'); assert.match(labels[19], /to \(0, 4\)\. 1 peg left\.$/); assert.equal(moves.length, 19); assert.match(s, /<div class="strip" role="group" tabindex="0" aria-label="/);
  const css = readFileSync(join(ROOT, 'site/review.css'), 'utf8'); assert.match(css, /\.strip\{[^}]*overflow-x:auto/); assert.match(css, /@media print\{\.strip\{flex-wrap:wrap/); assert.doesNotMatch(css.match(/\.strip\{[^}]*\}/)[0], /animation|transition|(?<!over)scroll-behavior/);
});
test('the weights are those of Weights.lean, and only a jump towards the chosen square is free', () => {
  near(G + G ** 2, 1, 1e-12); near(G, 0.618, 1e-3); assert.equal(steps(TARGET), 0); assert.ok(source('Soldiers/Weights.lean').includes('(p.1 - t.1).natAbs + (p.2 - t.2).natAbs'));
  for (let x = -6; x <= 6; x++) for (let y = -4; y <= 9; y++) for (const [dx, dy] of DIRECTIONS) { const [a, b, c] = [0, 1, 2].map((k) => [x + k * dx, y + k * dy]), lost = weight(a) + weight(b) - weight(c); assert.ok(lost > -1e-12); assert.equal(lost < 1e-12, steps(a) === steps(c) + 2, `${a} ${c}`); }
  let sum = 0; for (let x = -80; x <= 80; x++) for (let y = 0; y > -80; y--) sum += weight([x, y]); near(sum, 1, 1e-9);
});
test('another claim has another picture, or none', () => { no('fourways', '(-1, 0)', '(-2, 0)'); no('nojump', '∉ A', '∈ A'); no('onejump', 'insert', 'erase'); no('army', 'p.2 ≤ 0', 'p.2 ≤ 1'); no('game', 'CanReach 20 4', 'CanReach 19 4'); no('weighing', '5 ≤ n', '4 ≤ n'); });
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(soldiers).sort());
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
