// node --test scripts/     The pictures about Fibonacci Nim: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { ANSWERS, PILES, allowed, canWin, fib, nim, play, split, tree, winningStart } from './pictures/nim.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(nim, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

test('who can force a win is as in Lean: Attack.lean and the table of small piles', () => {
  // Again without canWin(): from the smallest pile up, with a table instead of a function that calls itself.
  const N = 34, win = Array.from({ length: N + 1 }, () => Array(2 * N + 1).fill(false)); for (let n = 1; n <= N; n++) for (let limit = 1; limit <= 2 * N; limit++) for (let k = 1; k <= Math.min(n, limit); k++) if (!win[n - k][2 * k]) win[n][limit] = true;
  for (let n = 0; n <= N; n++) for (let limit = 0; limit <= 2 * N; limit++) assert.equal(canWin(n, limit), win[n][limit], `${n} ${limit}`);
  const lost = []; for (let n = 2; n <= N; n++) if (!allowed(n, n).some((k) => winningStart(n, k))) lost.push(n); assert.deepEqual(lost, [2, 3, 5, 8, 13, 21, 34]);
  const s = source('FibNim/Attack.lean'); assert.ok(s.includes('∀ n < 22, 2 ≤ n → ((∃ k, WinningStart n k) ↔ n ∉ [2, 3, 5, 8, 13, 21])')); assert.ok(s.includes('WinningStart 17 k ↔ k = 1 ∨ k = 4')); assert.deepEqual(allowed(17, 17).filter((k) => winningStart(17, k)), [1, 4]); assert.ok(s.includes('WinningStart 4 1 ∧ ¬ WinningStart 4 2 ∧ ¬ WinningStart 4 3')); assert.deepEqual([1, 2, 3, 4].map((k) => winningStart(4, k)), [true, false, false, false]);
  assert.ok(s.includes('¬ CanWin (9 - 3 - 1) (2 * 1) ∧ CanWin (9 - 3 - 1) (2 * (3 + 1))')); assert.equal(canWin(5, 2), false); assert.equal(canWin(5, 8), true); assert.equal(winningStart(1, 1), false);
});
test('the split has no neighbours, there is only one, and its smallest part is a winning first move', () => {
  assert.deepEqual([0, 1, 2, 3, 4, 5, 6, 7].map(fib), [0, 1, 1, 2, 3, 5, 8, 13]); assert.ok(source('FibNim/Attack.lean').includes('IsSplit {6, 4, 2} 12')); assert.deepEqual(split(12), [2, 4, 6]);
  const found = {}; for (let bits = 0; bits < 1 << 8; bits++) { const J = [...Array(8).keys()].filter((i) => bits >> i & 1).map((i) => i + 2); if (J.every((j) => !J.includes(j + 1))) (found[J.reduce((t, j) => t + fib(j), 0)] ??= []).push(J); }
  for (let n = 1; n <= 54; n++) { assert.deepEqual(found[n], [split(n)], `${n}`); if (n > 1 && split(n).length > 1) assert.ok(winningStart(n, fib(split(n)[0])), `${n}`); }
});
test('the tree has every game from four coins, and the boxes have the right colour', () => {
  const s = of('gametree').svg, all = (t) => [t, ...t[2].flatMap(all)], boxes = all(tree(4, 3)); assert.equal(boxes.length, 14); assert.equal([...s.matchAll(/<rect /g)].length, boxes.length); assert.equal([...s.matchAll(/class="in"/g)].length, boxes.filter(([n, limit]) => canWin(n, limit)).length); assert.equal([...s.matchAll(/class="line" d="([^"]*)"/g)][0][1].split('M').length - 1, boxes.length - 1);
});
test('the piles from 2 to 13: the yellow ones are the Fibonacci numbers, and just there the second player wins', () => {
  assert.deepEqual([PILES[0], PILES.at(-1), PILES.length], [2, 13, 12]); const seen = [...of('whowins').svg.matchAll(/<rect class="(\w+)"[^>]*\/><text[^>]*>(\d+)<\/text><text[^>]*>(\w+)</g)].map((m) => [m[1], +m[2], m[3]]); assert.equal(seen.length, 12);
  for (const [cls, n, who] of seen) { assert.equal(cls === 'hit', [2, 3, 5, 8, 13].includes(n), `${n}`); assert.equal(who === 'second', cls === 'hit', `${n}`); }
});
test('the game from 12 keeps the rules, and the first player takes the last coin whatever the other does', () => {
  const moves = play(12, ANSWERS); assert.deepEqual(moves.map((m) => m.k), [1, 1, 2, 2, 1, 2, 3]); assert.equal(moves.reduce((t, m) => t + m.k, 0), 12); assert.ok(moves.at(-1).first); moves.forEach((m, i) => assert.ok(m.k >= 1 && m.k <= (i ? 2 * moves[i - 1].k : 11))); assert.throws(() => play(12, [3]), /may not be taken/);
  const labels = [...of('wholegame').svg.matchAll(/<svg [^>]*aria-label="([^"]*)"/g)].map((m) => m[1]); assert.equal(labels.length, 8); assert.match(labels[1], /takes 1 of 12 coins\. 12 = 8 \+ 3 \+ 1\./); assert.match(labels[7], /0 coins left\.$/);
  const always = (left, limit) => { const k = fib(split(left)[0]); if (k > limit) return false; return left === k || allowed(left - k, 2 * k).every((j) => left - k - j > 0 && always(left - k - j, 2 * j)); }; for (let n = 4; n <= 25; n++) if (split(n).length > 1) assert.ok(always(n, n - 1), `${n}`);
});
test('another claim has another picture, or none', () => { no('onemove', '2 * k', '3 * k'); no('gametree', '¬ CanWin', 'CanWin'); no('firsttakes', 'k < n', 'k ≤ n'); no('placelist', 'j + 1 ∉ J', 'j + 1 ∈ J'); no('whowins', '2 ≤ n', '1 ≤ n'); no('wholegame', 'm ≤ j', 'j ≤ m'); });
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(nim).sort());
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
