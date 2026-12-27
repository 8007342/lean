// Pictures for the cards about decision problems, machines with stacks, and certificates (openspec/changes/human-proof-cards/design.md,
// section 4). The rules are those of ../human-pictures.mjs: every number is computed from the data, and a picture that is not about the
// Lean of its card stops the build. Each type gives [width, height, text alternative, drawing, caption].
import { and, cell, refuse, text, upTo } from './base.mjs';

const squash = (s) => s.replace(/\s+/g, ' ');
export const need = (type, lean, ...parts) => { for (const s of parts) if (!squash(lean).includes(s)) refuse(type)(`“${s}” is not in this Lean`); };
const bits = (type, s) => { if (typeof s !== 'string' || !/^[01]*$/.test(s)) refuse(type)(`“${s}” is not a string of the bits 0 and 1`); return [...s]; };
export const row = (x, y, list, cls, w = 24) => list.map((b, i) => cell(x + i * (w + 2), y, w, 26, b, cls)).join('');
export const arrow = (x1, y, x2) => `<path class="line" d="M${x1} ${y} H${x2} M${x2 - 6} ${y - 4} L${x2} ${y} L${x2 - 6} ${y + 4}"/>`;
const say = (n, one) => `${n} ${one}${n === 1 ? '' : 's'}`;

/** The question of the examples: is the first bit 1? The empty string gets a no. The same is `firstBit` in lean/LeanBoard/PNP/Test.lean. */
export const firstBit = (s) => s[0] === '1';
/** Cook's example of a checker: w is accepted for a if 1 < w < a and w divides a. */
export const divides = (a, w) => 1 < w && w < a && a % w === 0;
const big = (v) => (v < 1e6 ? v.toLocaleString('en').replace(/,/g, ' ') : v < 1e9 ? `about ${Math.round(v / 1e6)} million` : v < 1e12 ? `about ${Math.round(v / 1e9)} billion` : `about ${Math.round(v / 1e12)} trillion`);

// Some inputs, each with the answer to one example question.
function questions({ strings }, lean) {
  if (!lean.includes('IsPolyTime L')) need('questions', lean, 'List Bool → Bool'); if (!Array.isArray(strings) || !strings.length || strings.length > 5) refuse('questions')('"strings" needs one to five strings of bits');
  if (new Set(strings.map(firstBit)).size < 2) refuse('questions')('there must be a string with the answer yes and one with no');
  const all = strings.map((s) => bits('questions', s)), y = (i) => 6 + i * 36;
  if (all.some((s) => s.length > 7)) refuse('questions')('a string has more than seven bits, and that does not fit');
  return [320, y(all.length), `The question “is the first bit 1?” for ${say(all.length, 'string')} of bits.`,
    all.map((s, i) => (s.length ? row(8, y(i), s, 'in') : text(8, y(i) + 18, 'the empty string', '', 'start')) + arrow(204, y(i) + 13, 240) + text(280, y(i) + 18, firstBit(strings[i]) ? 'yes' : 'no', 'num')).join(''),
    'An example of a decision problem: is the first bit 1? Every string gets one answer. The empty string has no first bit, so its answer is no.'];
}

// The stacks of a machine before it starts and after it has stopped.
function stacks({ input }, lean) {
  need('stacks', lean, '(Computability.encodingList Bool).encode', 'Computability.encodingBoolBool.encode'); const s = bits('stacks', input), n = s.length;
  if (n < 2 || n > 5) refuse('stacks')('"input" needs two to five bits');
  const base = 24 + 5 * 28, stack = (x, list, cls, name) => list.map((b, i) => cell(x, base - (list.length - i) * 28, 36, 26, b, cls)).join('') + `<path class="line strong" d="M${x - 5} ${base + 2} H${x + 41}"/>` + text(x + 18, base + 20, name), yes = firstBit(input) ? '1' : '0';
  return [320, base + 46, `Before: the input ${input} is on the input stack, with its first bit on top. After: only the answer ${yes} is on the output stack.`,
    text(66, 16, 'at the start', 'num') + text(254, 16, 'at the end', 'num') + stack(16, s, 'in', 'input') + stack(80, [], 'in', 'output') + stack(204, [], 'in', 'input') + stack(268, [yes], 'hit', 'output') + arrow(136, base - 40, 184) + text(160, base - 52, 'steps') + text(66, base + 40, `${n} bits`) + text(254, base + 40, `the answer ${yes === '1' ? 'yes' : 'no'}`),
    `A machine for the question “is the first bit 1?”, with the input ${input}. The first bit is on top. A machine may have more stacks. At the end all are empty but the one with the answer: 1 for yes, 0 for no.`];
}

// How n², which is a polynomial, and 2ⁿ, which is not, grow.
function growth({ sizes }, lean) {
  need('growth', lean, 'Turing.TM2ComputableInPolyTime'); if (!Array.isArray(sizes) || sizes.length < 2 || sizes.length > 4 || sizes.some((n, i) => !Number.isInteger(n) || n < 1 || n > 45 || n <= (sizes[i - 1] ?? 0))) refuse('growth')('"sizes" needs two to four rising whole numbers up to 45');
  const rows = sizes.map((n) => [n, big(n * n), big(2 ** n)]), y = (i) => 34 + i * 32, last = rows.at(-1);
  return [320, y(rows.length) + 4, `For an input of ${last[0]} bits, n² is ${last[1]} and 2ⁿ is ${last[2]}.`,
    text(40, 20, 'bits n', 'num') + text(122, 20, 'n² steps', 'num') + text(238, 20, '2ⁿ steps', 'num') + rows.map(([n, a, b], i) => cell(12, y(i), 56, 26, String(n), 'off') + cell(78, y(i), 88, 26, a, 'in') + cell(176, y(i), 136, 26, b, 'hit')).join(''),
    `n² is a polynomial, and so are 5n + 3 and n¹⁰⁰. The number 2ⁿ is not bounded by any polynomial. For ${last[0]} bits a machine that needs n² steps is done after ${last[1]}, and one that needs 2ⁿ steps after ${last[2]}.`];
}

// The two strings as one input, with their marks.
function pairing({ x, w }, lean) {
  need('pairing', lean, 'Computability.encodingProd'); const a = bits('pairing', x), b = bits('pairing', w), n = a.length + b.length, W = 26;
  if (!a.length || !b.length || n > 11) refuse('pairing')('"x" and "w" need one bit or more, and eleven together at most');
  const left = (320 - n * W) / 2, mid = left + a.length * W;
  return [320, 88, `One input of ${n} symbols: ${a.length} from x and then ${b.length} from w.`,
    row(left, 28, a, 'in') + row(mid, 28, b, 'hit') + text(left + (a.length * W) / 2 - 1, 20, 'x', 'num') + text(mid + (b.length * W) / 2 - 1, 20, 'w', 'num') + text(160, 78, `${a.length} + ${b.length} = ${n} symbols`),
    `Here x is ${x} and w is ${w}. They stand one after the other. The two colours are the two kinds of marks: they tell the machine which symbols are from x. The length of the input is ${a.length} + ${b.length} = ${n}.`];
}

/** Is the grid (4 rows of 4 numbers) a solved little Sudoku: 1 to 4 once in each row, column and box of 2 by 2? */
export const solved = (g) => { const ok = (l) => [...l].sort().join() === '1,2,3,4', N = upTo(4); return N.every((i) => ok(g[i]) && ok(N.map((j) => g[j][i])) && ok(N.map((j) => g[2 * Math.floor(i / 2) + Math.floor(j / 2)][2 * (i % 2) + (j % 2)]))); };
// A small Sudoku, empty and filled in.
function sudoku({ puzzle, filled }, lean) {
  need('sudoku', lean, '∃ w : List Bool'); const read = (s) => (/^[0-4]{4}( [0-4]{4}){3}$/.test(s ?? '') ? s.split(' ').map((r) => [...r].map(Number)) : refuse('sudoku')('a grid is four groups of four digits from 0 to 4, and 0 is an empty place')), p = read(puzzle), f = read(filled);
  if (!solved(f)) refuse('sudoku')('the filled grid is not a solution'); if (p.some((r, i) => r.some((v, j) => v && v !== f[i][j]))) refuse('sudoku')('the filled grid changes a number of the puzzle');
  const given = p.flat().filter(Boolean).length; if (given === 16) refuse('sudoku')('the puzzle has no empty place');
  const grid = (x0, g) => upTo(4).flatMap((i) => upTo(4).map((j) => `<rect class="${!p[i][j] && g[i][j] ? 'hit' : 'off'}" x="${x0 + j * 30}" y="${26 + i * 30}" width="30" height="30"/>${g[i][j] ? text(x0 + j * 30 + 15, 26 + i * 30 + 20, String(g[i][j]), 'num') : ''}`)).join('') + `<path class="line" d="M${x0} 26 h120 v120 h-120 Z M${x0 + 60} 26 v120 M${x0} 86 h120"/>`;
  return [320, 156, `A small Sudoku with ${given} numbers given, and the same one filled in.`, text(68, 18, 'the question x', 'num') + text(252, 18, 'a certificate w', 'num') + grid(8, p) + grid(192, f) + arrow(142, 86, 178),
    'The question: can this small Sudoku be filled in, with 1 to 4 once in each row, each column and each box of four? To find the numbers takes some thought. If somebody gives them to you, you can check them quickly. The filled-in grid is a certificate. Both would be written in bits.'];
}

// Cook's example: numbers that have a divisor. For a yes some w is accepted, for a no none is.
function divisors({ yes, no }, lean) {
  need('divisors', lean, 'L x = true ↔ ∃ w : List Bool', 'R (x, w) = true'); const tries = (a) => upTo(a - 2).map((i) => i + 2), good = (a) => tries(a).filter((w) => divides(a, w));
  if (![yes, no].every((a) => Number.isInteger(a) && a > 3 && a < 17)) refuse('divisors')('"yes" and "no" are whole numbers from 4 to 16'); if (!good(yes).length || good(no).length) refuse('divisors')(`${yes} must have a divisor, and ${no} must have none`);
  const line = (a, y) => { const l = tries(a), w = 19; return text(4, y + 18, String(a), 'num', 'start') + l.map((t, i) => `<rect class="${divides(a, t) ? 'hit' : 'off'}" x="${30 + i * (w + 1)}" y="${y}" width="${w}" height="26" rx="4"/>${text(30 + i * (w + 1) + w / 2, y + 18, String(t), divides(a, t) ? 'num' : '')}`).join(''); };
  return [320, 140, `For ${yes} the checker accepts ${and(good(yes))}. For ${no} it accepts nothing.`, text(4, 16, 'x', 'num', 'start') + text(30, 16, 'every w that might be accepted', '', 'start') + line(yes, 26) + text(30, 70, 'some w is accepted: yes', '', 'start') + line(no, 88) + text(30, 132, 'no w is accepted: no', '', 'start'),
    `The question: is x a product of two smaller numbers, both above 1? A certificate is a number w between 1 and x that divides x. For ${yes} the checker accepts ${and(good(yes))}, so the answer is yes. For ${no} it accepts none, so the answer is no. One accepted w is enough.`];
}

// Which lengths of w are allowed, for the polynomial p(n) = 2n.
function limit({ x, lengths }, lean) {
  need('limit', lean, 'w.length ≤ p.eval x.length'); const n = bits('limit', x).length, p = 2 * n;
  if (n < 1 || n > 5 || !Array.isArray(lengths) || lengths.length > 4 || !lengths.every((l) => Number.isInteger(l) && l >= 0 && l < 14) || !lengths.some((l) => l > p) || !lengths.some((l) => l <= p)) refuse('limit')('it needs one to five bits, and lengths below 14, one that is allowed and one that is not');
  const y = (i) => 62 + i * 30, X = (i) => 8 + i * 17, squares = (l, top, cls) => upTo(l).map((i) => `<rect class="${cls}" x="${X(i)}" y="${top}" width="15" height="18"/>`).join('');
  return [320, y(lengths.length) + 6, `x has ${n} bits, and p(${n}) is ${p}. ${lengths.map((l) => `A w of ${say(l, 'bit')} is ${l <= p ? 'allowed' : 'too long'}.`).join(' ')}`,
    squares(n, 6, 'in') + text(X(n) + 8, 20, `x: ${say(n, 'bit')}, so p(${n}) = ${p}`, 'num', 'start') + lengths.map((l, i) => (l ? squares(l, y(i), l <= p ? 'hit' : 'off') : text(8, y(i) + 14, 'empty', '', 'start')) + text(312, y(i) + 14, l <= p ? 'allowed' : 'too long', 'num', 'end')).join('') + `<path class="line dash" d="M${X(p) - 1} 36 V${y(lengths.length)}"/>` + text(X(p) + 5, 50, String(p), 'num', 'start'),
    `An example with the polynomial p(n) = 2n. Here x has ${say(n, 'bit')}, so w may have at most ${p}. The dashed line is this limit. The empty string is allowed too.`];
}

// One checker for every x.
function serve({ strings }, lean) {
  need('serve', lean, '∃ p : Polynomial ℕ, ∃ R', '∀ x,'); if (!Array.isArray(strings) || strings.length !== 3) refuse('serve')('"strings" needs three strings of bits');
  const all = strings.map((s) => bits('serve', s)); if (all.some((s) => !s.length || s.length > 4)) refuse('serve')('each string needs one to four bits');
  return [320, 122, 'Three different inputs, each with a line to the same box with p and R.', all.map((s, i) => row(8, 6 + i * 38, s, 'in') + `<path class="line" d="M124 ${19 + i * 38} L190 ${47 + i * 10}"/>`).join('') + '<rect class="hit" x="192" y="30" width="120" height="54" rx="8"/>' + text(252, 53, 'one p, one R', 'num') + text(252, 73, 'for all x'),
    `Three examples of x: ${and(strings)}. The same polynomial p and the same checker R must work for each of them, and for every other x.`];
}

// P inside NP.
function inside(p, lean) {
  need('inside', lean, 'P ⊆ NP');
  return [320, 172, 'A box called P inside a larger box called NP. In the part of NP outside P there is a question mark.', '<rect class="out" x="4" y="4" width="312" height="150" rx="10"/><rect class="in" x="24" y="44" width="150" height="92" rx="10"/>' + text(99, 80, 'P', 'big') + text(99, 104, 'quick to answer') + text(160, 28, 'NP: a yes is quick to confirm', 'num') + text(244, 84, '?', 'big') + text(244, 108, 'is anything here?'),
    'The theorem says that P lies inside NP. It does not say that there is something in NP outside P. That question is the prize problem, and it is not settled.'];
}

const NEEDS = { questions: ['strings'], stacks: ['input'], growth: ['sizes'], pairing: ['x', 'w'], sudoku: ['puzzle', 'filled'], divisors: ['yes', 'no'], limit: ['x', 'lengths'], serve: ['strings'], inside: [] };
export const machines = Object.fromEntries(Object.entries({ questions, stacks, growth, pairing, sudoku, divisors, limit, serve, inside }).map(([type, draw]) => [type, { needs: NEEDS[type], draw }]));
