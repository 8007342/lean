// Pictures for the cards about Fibonacci Nim (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Who can force a win is found by playing the whole tree of games, with the rules of lean/LeanBoard/Defs/FibonacciNim.lean.
// Each type gives [width, height, text alternative, drawing, caption]. The drawing of a game is a list of boards (draw() in base.mjs).
import { and, cell, refuse, text, upTo } from './base.mjs';
import { arrow, need } from './spin.mjs';

const MOVE = '∃ k, ∃ _ : 1 ≤ k ∧ k ≤ limit ∧ k ≤ n, ¬ CanWin (n - k) (2 * k)', FIRST = '1 ≤ k ∧ k < n ∧ ¬ CanWin (n - k) (2 * k)', SPLIT = '(∀ j ∈ J, 2 ≤ j ∧ j + 1 ∉ J) ∧ ∑ j ∈ J, Nat.fib j = n';
const WHO = '((∃ k, WinningStart n k) ↔ ¬ ∃ j, n = Nat.fib j)', HOW = '∃ J, IsSplit J n ∧ ∃ m ∈ J, (∀ j ∈ J, m ≤ j) ∧ WinningStart n (Nat.fib m)';
/** The numbers k that the rules allow with n coins and this limit. */
export const allowed = (n, limit) => upTo(Math.min(n, limit)).map((i) => i + 1);
const known = new Map();
/** The same step as `CanWin`: some allowed move leaves a position from which the other player cannot force a win. */
export function canWin(n, limit) { const key = `${n} ${limit}`; if (!known.has(key)) known.set(key, allowed(n, limit).some((k) => !canWin(n - k, 2 * k))); return known.get(key); }
export const winningStart = (n, k) => k >= 1 && k < n && !canWin(n - k, 2 * k);
/** `Nat.fib`: 0, 1, 1, 2, 3, 5, … */
export const fib = (j) => { let [a, b] = [0, 1]; for (let i = 0; i < j; i++) [a, b] = [b, a + b]; return a; };
/** The places of the split of n, the smallest first: take the largest Fibonacci number that fits, again and again. */
export function split(n) {
  const J = []; for (let rest = n; rest > 0;) { let j = 2; while (fib(j + 1) <= rest) j++; J.unshift(j); rest -= fib(j); }
  if (J.some((j) => j < 2 || J.includes(j + 1)) || J.reduce((s, j) => s + fib(j), 0) !== n) refuse('split')('two places must not be neighbours, and the sum must be right'); return J;
}
const coins = (n) => `${n} ${n === 1 ? 'coin' : 'coins'}`, sum = (n) => `${n} = ${split(n).map(fib).reverse().join(' + ')}`;
const coin = (x, y, r = 8) => `<circle class="hit" cx="${x}" cy="${y}" r="${r}"/>`, gone = (x, y, r = 8) => `<circle class="out" cx="${x}" cy="${y}" r="${r}"/>`, cross = (x, y) => `<path class="line" d="M${x - 4} ${y - 4}l8 8M${x - 4} ${y + 4}l8 -8"/>`;

function onemove(_, lean) {
  need('onemove', lean, MOVE); const [before, n, k] = [3, 7, 2], limit = 2 * before, X = (i) => 24 + 28 * i, ground = (m, y) => `<rect class="pane" x="${X(0) - 13}" y="${y - 13}" width="${28 * Math.min(...m) - 2}" height="26" rx="6"/>`;
  if (!allowed(n, limit).includes(k)) refuse('onemove')('the move must be allowed');
  return [320, 144, `First ${coins(n)}, with the limit ${limit}. ${k} of them are taken. Then ${coins(n - k)}, with the limit ${2 * k}.`,
    text(10, 16, `you: ${coins(n)} left, at most ${limit}`, 'num', 'start') + ground([n, limit], 38) + upTo(n).map((i) => (i < n - k ? coin(X(i), 38) : gone(X(i), 38) + cross(X(i), 38))).join('') + text(X(n) - 4, 43, `you take ${k}`, '', 'start')
    + arrow([X(2), 60], [X(2), 82], 'line thick') + text(10, 102, `the other: ${coins(n - k)} left, at most 2 × ${k} = ${2 * k}`, 'num', 'start') + ground([n - k, 2 * k], 124) + upTo(n - k).map((i) => coin(X(i), 124)).join(''),
    `An example. The other player has just taken ${before} coins, so you may take at most ${limit}. You take ${k}. Now the other may take at most ${2 * k}. The blue ground is as wide as the limit.`];
}
/** The tree of all games from this position: [coins, limit, the positions after each move]. */
export const tree = (n, limit) => [n, limit, allowed(n, limit).map((k) => tree(n - k, 2 * k))];
function gametree(_, lean) {
  need('gametree', lean, MOVE); const N = 4, root = tree(N, N - 1), w = 46, step = 53, Y = (d) => 10 + 50 * d; let leaf = 0, count = 0; const lines = [], boxes = [];
  const put = ([n, limit, next], d) => { const xs = next.map((t) => put(t, d + 1)), x = xs.length ? (xs[0] + xs.at(-1)) / 2 : 27.5 + step * leaf++; count++; for (const c of xs) lines.push(`M${x} ${Y(d) + 28}L${c} ${Y(d + 1)}`); boxes.push(cell(x - w / 2, Y(d), w, 28, n ? `${n}, ≤${limit}` : '0', canWin(n, limit) ? 'in' : 'out')); return x; };
  put(root, 0); if (leaf !== 6) refuse('gametree')('the drawing has room for six ends');
  return [320, Y(N) + 36, `All games from ${coins(N)} with the limit ${N - 1}, as a tree with ${count} boxes. From ${N} the player to move can force a win, by taking ${allowed(N, N - 1).filter((k) => !canWin(N - k, 2 * k)).join(' or ')}.`, `<path class="line" d="${lines.join('')}"/>${boxes.join('')}`,
    `All games from ${N} coins with the limit ${N - 1}. A box “3, ≤2” means: 3 coins are left, and one may take at most 2. Each line is a move. Blue: the player whose turn it is can force a win. Dashed: this player cannot.`];
}
function firsttakes(_, lean) {
  need('firsttakes', lean, FIRST); const n = 4, good = allowed(n, n).filter((k) => winningStart(n, k)), Y = (i) => 22 + 44 * i, X = (i) => 18 + 22 * i;
  return [320, 44 * n + 2, `The first moves from ${coins(n)}. ${allowed(n, n).map((k) => `Take ${k}: ${k === n ? 'not allowed' : winningStart(n, k) ? 'a winning first move' : 'not a winning first move'}.`).join(' ')}`,
    allowed(n, n).map((k, i) => upTo(n).map((j) => (j < n - k ? coin(X(j), Y(i)) : gone(X(j), Y(i)) + cross(X(j), Y(i)))).join('') + text(108, Y(i) - 4, k === n ? `take ${k}: not allowed` : `take ${k}: ${n - k} left, limit ${2 * k}`, k === n ? '' : 'num', 'start') + text(108, Y(i) + 14, k === n ? 'nothing would be left' : `the other ${canWin(n - k, 2 * k) ? 'can' : 'cannot'} force a win`, '', 'start')).join(''),
    `All first moves from ${n} coins. By this definition, only to take ${and(good)} is a winning first move.`];
}
function placelist(_, lean) {
  need('placelist', lean, SPLIT); const n = 12, J = split(n), w = 32, X = (j) => 60 + w * j, last = 7; if (fib(last) <= n || J.at(-1) >= last) refuse('placelist')('the list must go beyond the split');
  return [320, 104, `The places 0 to ${last} with the Fibonacci numbers ${upTo(last + 1).map(fib).join(', ')}. The places ${and(J)} are marked.`,
    text(54, 20, 'place', '', 'end') + text(54, 50, 'number', '', 'end') + upTo(last + 1).map((j) => text(X(j) + w / 2, 20, String(j)) + cell(X(j) + 2, 30, w - 4, 30, String(fib(j)), J.includes(j) ? 'hit' : j < 2 ? 'out' : 'off')).join('') + text(160, 90, `J = {${J.join(', ')}} and ${sum(n)}`, 'num'),
    `${n} coins. J has the places ${and(J)}. The numbers there are ${and(J.map(fib))}, and their sum is ${n}. No two of these places are neighbours. The two dashed places are not used.`];
}
export const PILES = upTo(12).map((i) => i + 2);
function whowins(_, lean) {
  need('whowins', lean, '(hn : 2 ≤ n)', WHO); const fibs = upTo(20).map(fib), first = PILES.filter((n) => allowed(n, n).some((k) => winningStart(n, k)));
  return [320, 122, PILES.map((n) => `${coins(n)}: ${first.includes(n) ? 'first' : 'second'} player.`).join(' '),
    PILES.map((n, i) => { const x = 6 + 52 * (i % 6), y = 8 + 56 * Math.floor(i / 6); return `<rect class="${fibs.includes(n) ? 'hit' : 'off'}" x="${x}" y="${y}" width="48" height="48" rx="4"/>${text(x + 24, y + 21, String(n), 'big')}${text(x + 24, y + 39, first.includes(n) ? 'first' : 'second')}`; }).join(''),
    `The piles with ${PILES[0]} to ${PILES.at(-1)} coins. Under each number stands the player who can force a win. A program has played all games for this. The yellow boxes are the Fibonacci numbers.`];
}
/** A game from n coins. The first player always takes the smallest part of the split; the other one takes the given numbers. */
export function play(n, answers) {
  const moves = []; let [left, limit, i] = [n, n - 1, 0];
  while (left > 0) { const first = moves.length % 2 === 0, k = first ? fib(split(left)[0]) : answers[i++]; if (!allowed(left, limit).includes(k)) refuse('wholegame')(`${k} may not be taken from ${left} with the limit ${limit}`); moves.push({ first, before: left, limit, k, left: left - k }); [left, limit] = [left - k, 2 * k]; }
  return moves;
}
export const ANSWERS = [1, 2, 2];
function wholegame(_, lean) {
  need('wholegame', lean, HOW); const n = 12, moves = play(n, ANSWERS), X = (i) => 16 + 28 * (i % 6), Y = (i) => 50 + 26 * Math.floor(i / 6); if (!moves.at(-1).first || moves.some((m) => m.first && canWin(m.left, 2 * m.k))) refuse('wholegame')('the first player must take the last coin');
  return [172, 122, `One game from ${coins(n)}, from left to right: the start, and then a board after each of the ${moves.length} moves.`, [[`The start: ${coins(n)}. The first player may take at most ${n - 1}.`, text(2, 14, `start: ${coins(n)}`, 'num', 'start') + text(2, 31, `at most ${n - 1}`, '', 'start') + upTo(n).map((i) => coin(X(i), Y(i))).join('')],
    ...moves.map((m, t) => [`Move ${t + 1}: the ${m.first ? 'first' : 'second'} player takes ${m.k} of ${coins(m.before)}. ${m.first ? `${sum(m.before)}. ` : ''}The limit was ${m.limit}. ${coins(m.left)} left.`,
      text(2, 14, `${m.first ? 'first' : 'second'} takes ${m.k}`, 'num', 'start') + text(2, 31, m.first ? sum(m.before) : `at most 2 × ${m.limit / 2} = ${m.limit}`, '', 'start') + upTo(m.before).map((i) => (i < m.left ? coin(X(i), Y(i)) : gone(X(i), Y(i)) + cross(X(i), Y(i)))).join('') + text(2, 110, `${coins(m.left)} left`, '', 'start')])],
    `One game from ${n} coins. Follow the boards from left to right. The first player takes the smallest part each time. The second player could have chosen other moves. The crosses are the coins taken just now.`];
}
export const nim = Object.fromEntries(Object.entries({ onemove, gametree, firsttakes, placelist, whowins, wholegame }).map(([k, draw]) => [k, { needs: [], draw }]));
