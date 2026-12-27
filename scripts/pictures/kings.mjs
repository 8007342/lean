// Pictures for the cards about the kings of a league (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// The leagues are read from lean/LeanBoard/Kings/Attack.lean. Its teams 0, 1, 2, 3 are called A, B, C, D here, because a team is no number.
// Each type gives [width, height, text alternative, drawing, caption].
import { and, cell, refuse, text, upTo } from './base.mjs';
import { arrow, need } from './spin.mjs';
import { read } from '../site-lib.mjs';

const LEAGUE = '(∀ a, ¬ beats a a) ∧ ∀ a b, a ≠ b → (beats a b ∧ ¬ beats b a) ∨ (beats b a ∧ ¬ beats a b)', KING = '∀ t, t ≠ k → beats k t ∨ ∃ m, beats k m ∧ beats m t', CHAMPION = '∀ t, t ≠ c → beats c t', WINS = '{t | beats a t}.ncard';
const EXISTS = '[Finite Team] [Nonempty Team] {beats : Team → Team → Prop} (h : IsLeague beats) : (∃ k, IsKing beats k)', MOST = '(∀ k, (∀ t, wins beats t ≤ wins beats k) → IsKing beats k)', ONLY = '(∀ c, IsChampion beats c → ∀ k, IsKing beats k ↔ k = c)', THREE = '((¬ ∃ c, IsChampion beats c) → ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ IsKing beats x ∧ IsKing beats y ∧ IsKing beats z)';
export const TEAMS = [0, 1, 2, 3], NAMES = 'ABCD';
/** A league of Attack.lean: the list of pairs [winner, loser] in `def four` or `def champ`. */
export function league(name) {
  const m = read('lean/LeanBoard/Kings/Attack.lean').match(new RegExp(`def ${name} \\(a b : Fin 4\\) : Prop :=\\s*\\(a, b\\) ∈ \\[([^\\]]*)\\]`)); if (!m) refuse('league')(`there is no “${name}” in Attack.lean`);
  const n = m[1].replaceAll('Fin 4', '').match(/\d/g).map(Number), pairs = upTo(n.length / 2).map((i) => [n[2 * i], n[2 * i + 1]]); if (!isLeague(TEAMS, (a, b) => pairs.some(([x, y]) => x === a && y === b))) refuse('league')('every two teams must have played once'); return pairs;
}
/** The definitions of Defs/Kings.lean, for a finite list of teams. */
export const isLeague = (teams, beats) => teams.every((a) => !beats(a, a) && teams.every((b) => a === b || beats(a, b) !== beats(b, a)));
export const between = (teams, beats, k, t) => teams.filter((m) => beats(k, m) && beats(m, t));
export const isKing = (teams, beats, k) => teams.every((t) => t === k || beats(k, t) || between(teams, beats, k, t).length > 0);
export const isChampion = (teams, beats, c) => teams.every((t) => t === c || beats(c, t));
export const beaten = (teams, beats, a) => teams.filter((t) => beats(a, t));
const of = (name) => { const pairs = league(name), beats = (a, b) => pairs.some(([x, y]) => x === a && y === b); return { pairs, beats, kings: TEAMS.filter((k) => isKing(TEAMS, beats, k)), wins: TEAMS.map((a) => beaten(TEAMS, beats, a).length) }; };
const names = (list) => and(list.map((t) => NAMES[t])), win = (n) => `${n} ${n === 1 ? 'win' : 'wins'}`;

const disc = ([x, y], name, cls = 'pt', r = 13) => `<circle class="${cls}" cx="${x}" cy="${y}" r="${r}"/>${text(x, y + 5, name, 'num')}`;
/** An arrow from the edge of one disc to the edge of another. */
const game = ([x, y], [X, Y], cls = 'line', r = 15) => { const d = Math.hypot(X - x, Y - y), [a, b] = [(X - x) / d, (Y - y) / d]; return arrow([x + r * a, y + r * b], [X - r * a, Y - r * b], cls); };
const corners = (x, y, s) => [[x, y], [x + s, y], [x + s, y + s], [x, y + s]];
const graph = (at, pairs, tone = () => 'pt', line = () => 'line') => pairs.map(([a, b]) => game(at[a], at[b], line(a, b))).join('') + TEAMS.map((t) => disc(at[t], NAMES[t], tone(t))).join('');
const said = (pairs) => TEAMS.map((a) => [a, pairs.filter((p) => p[0] === a).map((p) => p[1])]).filter(([, l]) => l.length).map(([a, l]) => `${NAMES[a]} has beaten ${names(l)}.`).join(' ');

function games(p, lean) {
  const { pairs, beats, wins } = of('four'), at = corners(20, 24, 80), show = { pairs: LEAGUE, wins: WINS }; if (!Object.hasOwn(show, p.show)) refuse('games')('show must be one of pairs, wins'); need('games', lean, show[p.show]);
  if (p.show === 'wins') return [320, 126, said(pairs) + ` The numbers of wins are ${and(wins)}.`, graph(at, pairs) + TEAMS.map((a) => text(140, 26 + 26 * a, `${NAMES[a]} beat ${names(beaten(TEAMS, beats, a))}: ${win(wins[a])}`, 'num', 'start')).join(''), 'A league of four teams. Each arrow goes from the winner to the loser. The number of wins of a team is the number of arrows that start at it.'];
  const X = (i) => 158 + 40 * i, Y = (i) => 22 + 26 * i;
  return [320, 126, said(pairs), graph(at, pairs) + TEAMS.map((b) => text(X(b) + 19, 14, NAMES[b], 'num')).join('') + TEAMS.map((a) => text(144, Y(a) + 17, NAMES[a], 'num') + TEAMS.map((b) => (a === b ? cell(X(b), Y(a), 38, 24, '–', 'off') : cell(X(b), Y(a), 38, 24, beats(a, b) ? 'won' : 'lost', beats(a, b) ? 'in' : 'off'))).join('')).join(''),
    `A league of four teams with ${pairs.length} games. Each arrow goes from the winner to the loser. The table says the same: each row is a team, and each column is the other team.`];
}
function twoways(_, lean) {
  need('twoways', lean, KING); const { beats, kings } = of('four'), k = 3; if (!kings.includes(k)) refuse('twoways')('this team must be a king'); const others = TEAMS.filter((t) => t !== k);
  return [320, 132, `Team ${NAMES[k]} and each other team. ${others.map((t) => (beats(k, t) ? `${NAMES[k]} has beaten ${NAMES[t]}.` : `${NAMES[k]} has beaten ${names(between(TEAMS, beats, k, t))}, and ${names(between(TEAMS, beats, k, t))} has beaten ${NAMES[t]}.`)).join(' ')}`,
    others.map((t, i) => { const x = 54 + 106 * i, K = [x - 30, 90], T = [x + 30, 90], M = [x, 42], direct = beats(k, t), m = between(TEAMS, beats, k, t)[0]; return text(x, 16, `${NAMES[k]} and ${NAMES[t]}`, 'num') + (direct ? game(K, T, 'line thick') : game(K, M, 'line thick') + game(M, T, 'line thick') + game(T, K, 'line dash') + disc(M, NAMES[m])) + disc(K, NAMES[k], 'hit') + disc(T, NAMES[t], 'in') + text(x, 124, direct ? 'one step' : 'two steps'); }).join(''),
    `Team ${NAMES[k]} in our league of four teams. It has beaten ${names(others.filter((t) => beats(k, t)))}. ${names(others.filter((t) => !beats(k, t)))} have beaten it, as the dashed arrows show. But ${NAMES[k]} has beaten a team that has beaten them.`];
}
function champion(p, lean) {
  const show = { all: CHAMPION, only: ONLY }; if (!Object.hasOwn(show, p.show)) refuse('champion')('show must be one of all, only'); need('champion', lean, show[p.show]);
  const { pairs, beats, kings, wins } = of('champ'), c = TEAMS.find((t) => isChampion(TEAMS, beats, t)), rest = TEAMS.filter((t) => t !== c), at = corners(20, 24, 80); if (kings.join() !== String(c)) refuse('champion')('the champion must be the only king');
  return [320, 126, said(pairs) + ` ${NAMES[c]} is a champion.`, graph(at, pairs, (t) => (t === c ? 'hit' : 'pt'), (a) => (a === c ? 'line thick' : 'line')) + (p.show === 'all' ? TEAMS.map((a) => text(140, 26 + 26 * a, `${NAMES[a]}: ${win(wins[a])} of ${rest.length}`, a === c ? 'num' : '', 'start')).join('') : TEAMS.map((a) => text(140, 26 + 26 * a, a === c ? `${NAMES[a]}: a king` : `${NAMES[a]}: no answer to ${NAMES[c]}`, a === c ? 'num' : '', 'start')).join('')),
    p.show === 'all' ? `Another league. Team ${NAMES[c]} has beaten all others, so it is a champion. ${names(rest)} have ${win(wins[rest[0]])} each.` : `A league with a champion, team ${NAMES[c]}. Nobody has beaten ${NAMES[c]}. So no other team can say to ${NAMES[c]}: “I beat a team that beat you.”`];
}
function crowns(_, lean) {
  need('crowns', lean, MOST); const { pairs, kings, wins } = of('four'), most = Math.max(...wins), top = TEAMS.filter((t) => wins[t] === most), few = kings.filter((t) => wins[t] < most), none = TEAMS.filter((t) => !kings.includes(t)); if (!top.every((t) => kings.includes(t)) || top.length !== 2 || few.length !== 1 || none.length !== 1) refuse('crowns')('two teams must share the most wins, and one more must be a king');
  return [320, 126, said(pairs) + ` The kings are ${names(kings)}.`, graph(corners(20, 24, 80), pairs, (t) => (kings.includes(t) ? 'hit' : 'pt')) + TEAMS.map((t) => text(140, 26 + 26 * t, `${NAMES[t]}: ${win(wins[t])}, ${kings.includes(t) ? 'a king' : 'no king'}`, top.includes(t) ? 'num' : '', 'start')).join(''),
    `A league with exactly ${kings.length} kings, in yellow. ${names(top)} share the most wins. ${NAMES[few[0]]} is a king with only ${win(wins[few[0]])}. ${NAMES[none[0]]} has ${win(wins[none[0]])} too, and it is no king.`];
}
/** Two leagues that are not covered: two teams that drew, and the teams 0, 1, 2, … where the larger number wins. */
function without(_, lean) {
  need('without', lean, EXISTS); const draw = [0, 1]; if (isLeague(draw, () => false) || draw.some((k) => isKing(draw, () => false, k))) refuse('without')('a draw must leave no king');
  const n = 4, some = upTo(n + 2), beats = (a, b) => b < a; if (upTo(n + 1).some((k) => isKing(some, beats, k))) refuse('without')('no team may have an answer to the next one'); const x = (i) => 146 + 40 * i;
  return [320, 108, 'Left: two teams that drew. Right: the teams 0, 1, 2, 3 and so on without end. Each team has lost to all teams with a larger number.', text(48, 16, 'a draw', 'num') + `<path class="line dash" d="M39 60h18"/>` + disc([24, 60], 'A') + disc([72, 60], 'B') + text(48, 100, 'no king') + `<path class="off" d="M112 8v92"/>` + text(214, 16, 'teams without end', 'num') + upTo(n - 1).map((i) => game([x(i + 1), 60], [x(i), 60])).join('') + upTo(n).map((i) => disc([x(i), 60], String(i))).join('') + text(x(n) - 6, 65, '…', 'num') + text(214, 100, 'no king'),
    'Two cases that the claim leaves out. Left: a draw. Neither team has beaten the other. Right: endlessly many teams, and the larger number always wins. No team has an answer to the next one.'];
}
/** The way of the proof: a king with the most wins, and then twice the best team among those that have beaten the last one. */
export function chain(pairs) {
  const beats = (a, b) => pairs.some(([x, y]) => x === a && y === b), best = (list) => list.reduce((m, t) => (beaten(list, beats, t).length > beaten(list, beats, m).length ? t : m)), steps = [{ from: TEAMS, king: best(TEAMS) }];
  for (let i = 0; i < 2; i++) { const from = TEAMS.filter((t) => beats(t, steps.at(-1).king)); if (!from.length) refuse('nextking')('there must be no champion'); steps.push({ from, king: best(from) }); } return steps;
}
function nextking(_, lean) {
  need('nextking', lean, THREE); const { pairs, kings } = of('four'), steps = chain(pairs), found = steps.map((s) => s.king); if (new Set(found).size !== 3 || found.some((t) => !kings.includes(t))) refuse('nextking')('three different kings must be found');
  return [320, 142, steps.map((s, i) => (i ? `${names(s.from)} ${s.from.length > 1 ? 'have' : 'has'} beaten ${NAMES[found[i - 1]]}. The next king is ${NAMES[s.king]}.` : `The first king is ${NAMES[s.king]}.`)).join(' '),
    steps.map((s, i) => { const last = found[i - 1]; return text(54 + 106 * i, 14, `${'xyz'[i]} = ${NAMES[s.king]}`, 'num') + graph(corners(22 + 106 * i, 38, 64), pairs, (t) => (t === s.king ? 'hit' : i && s.from.includes(t) ? 'in' : 'pt'), (a, b) => (b === last ? 'line strong' : 'off')) + text(54 + 106 * i, 134, i ? `beat ${NAMES[last]}: ${names(s.from)}` : 'most wins'); }).join(''),
    `How the proof finds three kings. The first has the most wins. The next comes from the teams that have beaten the last king: the one with the most wins among them. Thick arrows show who has beaten the last king.`];
}
export const kings = Object.fromEntries(Object.entries({ games, twoways, champion, crowns, without, nextking }).map(([k, draw]) => [k, { needs: ['games', 'champion'].includes(k) ? ['show'] : [], draw }]));
