// Pictures for the cards about peg solitaire (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// The games are read from lean/LeanBoard/Solitaire/Games.lean and played here with the rules of Defs/PegSolitaire.lean, jump by jump.
// Each type gives [width, height, text alternative, drawing, caption]. A hole is [row, column], counted from 0 to 6.
import { and, refuse, text, upTo } from './base.mjs';
import { arrow, need } from './spin.mjs';
import { read } from '../site-lib.mjs';

const CROSS = '(Finset.range 7 ×ˢ Finset.range 7).filter fun h => (2 ≤ h.1 ∧ h.1 ≤ 4) ∨ (2 ≤ h.2 ∧ h.2 ≤ 4)', FOUR = 'english ∪ {(1, 1), (1, 5), (5, 1), (5, 5)}';
const LINE = '(b.1 = a.1 ∧ c.1 = a.1 ∧ (b.2 = a.2 + 1 ∧ c.2 = a.2 + 2 ∨ a.2 = b.2 + 1 ∧ a.2 = c.2 + 2)) ∨ (b.2 = a.2 ∧ c.2 = a.2 ∧ (b.1 = a.1 + 1 ∧ c.1 = a.1 + 2 ∨ a.1 = b.1 + 1 ∧ a.1 = c.1 + 2))';
const JUMP = '∃ a b c, InLine a b c ∧ a ∈ P ∧ b ∈ P ∧ c ∈ B ∧ c ∉ P ∧ Q = insert c ((P.erase a).erase b)', REACH = '| start : Reach B P P | jump {Q R : Finset (ℕ × ℕ)} : Reach B P Q → Jump B Q R → Reach B P R', END = 'Reach B (B.erase s) {q}';
const P1 = '(∀ q, CanEnd english (3, 3) q ↔ q ∈ ({(3, 3), (0, 3), (6, 3), (3, 0), (3, 6)} : Finset (ℕ × ℕ)))', P2 = '(¬ ∃ q, CanEnd french (3, 3) q)', P3 = '(CanEnd english s q ↔ s.1 % 3 = q.1 % 3 ∧ s.2 % 3 = q.2 % 3)';
const P4 = '((∃ q, CanEnd french s q) ↔ (3 ∣ s.1 ∧ ¬ 3 ∣ s.2) ∨ (¬ 3 ∣ s.1 ∧ 3 ∣ s.2))', P5 = '(CanEnd french s q ↔ 3 ∣ s.1 + q.1 ∧ 3 ∣ s.2 + q.2)';
const same = ([a, b], [c, d]) => a === c && b === d, name = ([r, c]) => `(${r}, ${c})`;
export const has = (P, h) => P.some((x) => same(x, h));
/** The definitions of Defs/PegSolitaire.lean. */
const mid = (i) => i >= 2 && i <= 4, all = upTo(7).flatMap((r) => upTo(7).map((c) => [r, c]));
export const EXTRA = [[1, 1], [1, 5], [5, 1], [5, 5]], english = all.filter(([r, c]) => mid(r) || mid(c)), french = all.filter((h) => has(english, h) || has(EXTRA, h));
export const inLine = (a, b, c) => [[0, 1], [0, -1], [1, 0], [-1, 0]].some(([x, y]) => same(b, [a[0] + x, a[1] + y]) && same(c, [a[0] + 2 * x, a[1] + 2 * y]));
/** One jump from a over b to c, or null if the rules forbid it. */
export const jump = (B, P, a, b, c) => (inLine(a, b, c) && has(P, a) && has(P, b) && has(B, c) && !has(P, c) ? [...P.filter((h) => !same(h, a) && !same(h, b)), c] : null);
export const but = (B, s) => B.filter((h) => !same(h, s));
/** The written games: the first empty hole, the hole of the last peg, and the jumps as [from, over, to]. */
export function games(def) {
  const s = read('lean/LeanBoard/Solitaire/Games.lean'), at = s.indexOf(`def ${def} :`); if (at < 0) refuse('pwhole')(`“def ${def}” is not in Games.lean`);
  return [...s.slice(at, s.indexOf('\n\n', at)).matchAll(/\(\((\d), (\d)\), \((\d), (\d)\),\s*\[([\d,\s]*)\]\)/g)].map((m) => ({ s: [+m[1], +m[2]], q: [+m[3], +m[4]], jumps: m[5].match(/\d{4}/g).map((x) => { const [a, b, c, d] = [...x].map(Number); return [[a, b], [(a + c) / 2, (b + d) / 2], [c, d]]; }) }));
}
/** The boards of a game: the start, and one after each jump. */
export function play(B, g) { const out = [but(B, g.s)]; for (const [i, j] of g.jumps.entries()) { const next = jump(B, out[i], ...j); if (!next) refuse('pwhole')(`the rules forbid jump ${i + 1}`); out.push(next); } return out; }
/** The answers of the theorem. */
export const ends = { english: (s, q) => s[0] % 3 === q[0] % 3 && s[1] % 3 === q[1] % 3, french: (s, q) => starts(s) && (s[0] + q[0]) % 3 === 0 && (s[1] + q[1]) % 3 === 0 };
export const starts = (s) => (s[0] % 3 === 0) !== (s[1] % 3 === 0);
export const colour = (k, [r, c]) => (r + k * c) % 3;

const f1 = (x) => String(Math.round(x * 10) / 10), M = [3, 3], END_MIDDLE = () => games('englishGames').find((g) => same(g.s, M) && same(g.q, M));
/** A board with its corner at (x, y) and holes w apart. */
const board = (B, x, y, w) => { const X = (h) => x + w * (h[1] + 0.5), Y = (h) => y + w * (h[0] + 0.5), at = (h) => [X(h), Y(h)], ring = (cls, r) => (h) => `<circle class="${cls}" cx="${f1(X(h))}" cy="${f1(Y(h))}" r="${f1(w * r)}"/>`; return { at, X, Y, holes: `<path class="off" d="${B.map((h) => `M${f1(X(h) + w * 0.42)} ${f1(Y(h))}a${f1(w * 0.42)} ${f1(w * 0.42)} 0 1 1 0-.1`).join('')}"/>`,
  pegs: (P) => `<path class="pegs" d="${P.map((h) => `M${f1(X(h))} ${f1(Y(h))}h0`).join('')}"/>`, hit: ring('hit', 0.42), out: ring('out', 0.36), cross: (h) => `<path class="line" d="M${f1(X(h) - w / 5)} ${f1(Y(h) - w / 5)}l${f1(w * 0.4)} ${f1(w * 0.4)}m0 ${f1(-w * 0.4)}l${f1(-w * 0.4)} ${f1(w * 0.4)}"/>`,
  numbers: upTo(7).map((i) => text(f1(x + w * (i + 0.5)), y - 4, String(i), 'num') + text(x - 4, f1(y + w * (i + 0.5) + 5), String(i), 'num', 'end')).join('') }; };
const after = (b, P, [a, o, c]) => b.pegs(P.filter((h) => !same(h, c))) + b.out(a) + b.cross(o) + b.hit(c) + b.pegs([c]), pegs = (n) => `${n} ${n === 1 ? 'peg' : 'pegs'}`;

function pboard(p, lean) {
  need('pboard', lean, p.show === 'english' ? CROSS : FOUR); const B = { english, french }[p.show] ?? refuse('pboard')('show must be english or french'), b = board(B, 84, 22, 23), rows = upTo(7).map((r) => B.filter((h) => h[0] === r).length);
  return [320, 188, `A board of ${B.length} holes. The rows 0 to 6 have ${and(rows)} holes. The columns are numbered from 0 to 6 too.${p.show === 'french' ? ` Four holes are yellow: ${and(EXTRA.map(name))}.` : ''}`, b.holes + b.numbers + (p.show === 'french' ? EXTRA.map(b.hit).join('') : ''),
    p.show === 'french' ? `The French board with ${B.length} holes. The four yellow ones are added to the English board.` : `The English board with ${B.length} holes. The first number of a hole is its row, and the second one is its column.`];
}
function pline(_, lean) {
  need('pline', lean, LINE); const a = M, b = board(english, 78, 6, 24), W = [[0, 1], [0, -1], [1, 0], [-1, 0]].map(([x, y]) => [[3 + x, 3 + y], [3 + 2 * x, 3 + 2 * y]]); if (!W.every(([o, c]) => inLine(a, o, c))) refuse('pline')('all four must be lines');
  return [320, 180, `The English board. The hole in the middle has the letter a. To the right, to the left, below and above it are a hole b and, behind that, a hole c.`, b.holes + b.hit(a) + [[a, 'a'], ...W.flatMap(([o, c]) => [[o, 'b'], [c, 'c']])].map(([h, s]) => text(f1(b.X(h)), f1(b.Y(h) + 5), s, 'num')).join(''),
    `All choices of b and c if a is the hole ${name(a)}. There are four of them: to the right, to the left, down and up.`];
}
function pjump(_, lean) {
  need('pjump', lean, JUMP); const P = but(english, M), j = [[3, 1], [3, 2], M], Q = jump(english, P, ...j), l = board(english, 6, 24, 20), r = board(english, 172, 24, 20), up = ([x, y], d) => [x, y - d]; if (!Q) refuse('pjump')('the rules must allow it');
  return [320, 172, `The English board, twice. Before the jump there are ${P.length} pegs, and only ${name(M)} is empty. An arrow leads from ${name(j[0])} to ${name(M)}. After it a peg stands in ${name(M)}, the holes ${name(j[0])} and ${name(j[1])} are empty, and ${Q.length} pegs are left.`, l.holes + l.pegs(P) + arrow(up(l.at(j[0]), 9), up(l.at(M), 9), 'line thick') + r.holes + after(r, Q, j) + text(76, 15, `P: ${P.length} pegs`, 'num') + text(242, 15, `Q: ${Q.length} pegs`, 'num'),
    `One jump from a = ${name(j[0])} over b = ${name(j[1])} into c = ${name(M)}. Dashed: the peg has left this hole. Cross: this peg was taken away. Yellow: here the peg has landed.`];
}
const strip = (type, count) => { const g = END_MIDDLE(), B = play(english, g); if (B.at(-1).length !== 1 || !same(B.at(-1)[0], g.q)) refuse(type)('one peg must be left, in the right hole'); return B.slice(0, count).map((P, i) => { const j = g.jumps[i - 1], b = board(english, 4, 24, 24); return [j ? `Jump ${i}: from ${name(j[0])} over ${name(j[1])} to ${name(j[2])}. ${pegs(P.length)} left.` : `The start: ${pegs(P.length)}, and ${name(g.s)} is empty.`, b.holes + (j ? after(b, P, j) : b.pegs(P)) + text(4, 15, `${i ? `jump ${i}` : 'start'}: ${pegs(P.length)}`, 'num', 'start')]; }); };
function preach(_, lean) {
  need('preach', lean, REACH); const S = strip('preach', 4);
  return [176, 196, `${S.length} boards, one after the other: the start, and the board after each of three jumps.`, S, `The start and the first ${S.length - 1} jumps of a game. Each of these ${S.length} boards can be reached from the start, also the start itself.`];
}
function pwhole(_, lean) {
  need('pwhole', lean, END); const S = strip('pwhole');
  return [176, 196, `A whole game from left to right: the start, and then a board after each of the ${S.length - 1} jumps.`, S, `One example on the English board, with s = q = ${name(M)}: ${S.length - 1} jumps, from left to right. Yellow is the peg that has just landed. The cross is the peg it jumped over.`];
}
const answer = (B, on, s, w = 23) => { const b = board(B, 84, 22, w), Q = B.filter((q) => on(s, q)); return [Q, b.holes + b.numbers + (has(Q, s) ? '' : b.out(s)) + Q.map(b.hit).join('') + (has(Q, s) ? b.out(s) : '') + b.pegs(Q)]; };
function pfive(_, lean) {
  need('pfive', lean, P1); const [Q, body] = answer(english, ends.english, M); if (Q.length !== 5 || !Q.every((q) => P1.includes(name(q)))) refuse('pfive')('it must be the five holes of the claim');
  return [320, 188, `The English board. Five holes are yellow and have a dot: ${and(Q.map(name))}.`, body, `The five holes of the claim are yellow, each with a dot. At the start the hole ${name(M)} is empty, and all others have a peg.`];
}
function pthree(_, lean) {
  need('pthree', lean, P2); const b = board(french, 84, 6, 23), P = but(french, M), n = upTo(3).map((i) => P.filter((h) => colour(1, h) === i).length);
  return [320, 188, `The French board with a number 0, 1 or 2 in each hole but the middle one. The numbers follow one another along each row and each column. Each number occurs ${n[0]} times.`, b.holes + P.map((h) => text(f1(b.X(h)), f1(b.Y(h) + 5), String(colour(1, h)), 'num')).join('') + text(164, 182, `${n[0]} pegs of each kind`, 'num'),
    'The idea of the proof. Each jump changes how many 0s, 1s and 2s have a peg, all three by one. So they stay all even or all odd. One peg alone would be 1, 0 and 0.'];
}
function pany(_, lean) {
  need('pany', lean, P3); const s = [0, 2], [Q, body] = answer(english, ends.english, s);
  return [320, 188, `The English board. The first empty hole is ${name(s)}. ${Q.length} holes are yellow and have a dot: ${and(Q.map(name))}.`, body, `An example with s = ${name(s)}, the dashed ring. The claim says that the last peg can stand in the ${Q.length} yellow holes, and in no other. Here s is one of them.`];
}
function psixteen(_, lean) {
  need('psixteen', lean, P4); const b = board(french, 84, 22, 23), S = french.filter(starts);
  return [320, 188, `The French board. ${S.length} holes are yellow and have a dot: ${and(S.map(name))}.`, b.holes + b.numbers + S.map(b.hit).join('') + b.pegs(S), `The ${S.length} yellow holes meet the condition. For each of them, one of its two numbers is a multiple of 3 and the other is not. The multiples of 3 here are 0, 3 and 6.`];
}
function pfrench(_, lean) {
  need('pfrench', lean, P5); const s = [0, 4], [Q, body] = answer(french, ends.french, s), q = Q.find((h) => same(h, [3, 5]));
  return [320, 188, `The French board. The first empty hole is ${name(s)}, with a dashed ring. ${Q.length} holes are yellow and have a dot: ${and(Q.map(name))}.`, body, `An example with s = ${name(s)}, the dashed ring. The claim allows the ${Q.length} yellow holes. For q = ${name(q)} the rows give ${s[0]} + ${q[0]} = ${s[0] + q[0]}, and the columns ${s[1]} + ${q[1]} = ${s[1] + q[1]}.`];
}
export const solitaire = Object.fromEntries(Object.entries({ pboard, pline, pjump, preach, pwhole, pfive, pthree, pany, psixteen, pfrench }).map(([k, draw]) => [k, { needs: k === 'pboard' ? ['show'] : [], ...(k === 'pboard' ? { shows: ['english', 'french'] } : {}), draw }]));
