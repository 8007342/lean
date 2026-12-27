// Pictures for the cards about reductions between decision problems (openspec/changes/human-proof-cards/design.md, section 4). The rules
// are those of ../human-pictures.mjs: every string and every answer is computed, and a picture that is not about the Lean of its card stops
// the build. Each type gives [width, height, text alternative, drawing, caption].
import { and, cell, refuse, text, upTo } from './base.mjs';
import { arrow, firstBit, need, row } from './machines.mjs';

/** The two questions of the examples. A: is there a 1 in the string? B: is the first bit 1? */
export const hasOne = (s) => s.includes('1');
export { firstBit };
/** The rules from strings to strings: one that is a reduction from A to B, and two that are not. */
export const RULES = { leaveOut: (s) => s.replaceAll('0', ''), same: (s) => s, oneInFront: (s) => `1${s}` };
const ALL = ['', '0', '10', '011', '0110', '000'], yes = (v) => (v ? 'yes' : 'no'), name = (s) => s || 'the empty string';
const string = (x, y, s) => (s ? row(x, y, [...s], 'in', 16) : text(x, y + 18, 'empty', '', 'start'));

// What a machine leaves on its output stack, when it computes the first rule.
function rewrite({ input }, lean) {
  need('rewrite', lean, '(f : List Bool → List Bool)', '(Computability.encodingList Bool).encode (Computability.encodingList Bool).encode'); if (typeof input !== 'string' || !/^[01]{2,5}$/.test(input)) refuse('rewrite')('"input" needs two to five bits');
  const out = RULES.leaveOut(input); if (!out || out === input) refuse('rewrite')('the rule must change the input and leave something');
  const base = 24 + 5 * 28, stack = (x, s, cls, t) => [...s].map((b, i) => cell(x, base - (s.length - i) * 28, 36, 26, b, cls)).join('') + `<path class="line strong" d="M${x - 5} ${base + 2} H${x + 41}"/>` + text(x + 18, base + 20, t);
  return [320, base + 28, `Before: the string ${input} is on the input stack. After: the string ${out} is on the output stack.`,
    text(66, 16, 'at the start', 'num') + text(254, 16, 'at the end', 'num') + stack(16, input, 'in', 'input') + stack(80, '', 'in', 'output') + stack(204, '', 'in', 'input') + stack(268, out, 'hit', 'output') + arrow(136, base - 40, 184) + text(160, base - 52, 'steps'),
    `An example: the rule f that leaves out every 0. From ${input} it makes ${out}. The first bit is on top. At the end the output stack holds the whole string f(x), not only one bit.`];
}

const head = (y) => text(8, y, 'x', 'num', 'start') + text(101, y, 'A', 'num') + text(152, y, 'f(x)', 'num', 'start') + text(265, y, 'B', 'num');
const line = (f, y) => (s) => { const a = hasOne(s), b = firstBit(f(s)), cls = a === b ? 'off' : 'hit'; return string(8, y, s) + cell(82, y, 38, 26, yes(a), cls) + arrow(124, y + 13, 146) + string(152, y, f(s)) + cell(246, y, 38, 26, yes(b), cls) + text(303, y + 19, a === b ? '=' : '≠', 'big'); };
const agree = (f, s) => hasOne(s) === firstBit(f(s));
function reduce({ show }, lean) {
  need('reduce', lean, '∃ f : List Bool → List Bool', '∀ x, A x = true ↔ B (f x) = true');
  const f = RULES.leaveOut, made = ALL.map(f), said = (g, l) => l.map((s) => `${name(s)}: ${yes(hasOne(s))} and ${yes(firstBit(g(s)))}`).join('; ');
  if (show === 'rule') {
    const from = ALL.filter((s) => f(s) === '11'); if (from.length < 2 || made.some((s) => s.includes('0'))) refuse('reduce')('the rule must send two strings to one, and leave some string out');
    return [320, 26 + ALL.length * 32, ALL.map((s) => `${name(s)} becomes ${name(f(s))}`).join(', ') + '.', text(24, 16, 'x', 'num', 'start') + text(204, 16, 'f(x)', 'num', 'start') + ALL.map((s, i) => string(24, 24 + i * 32, s) + arrow(130, 37 + i * 32, 184) + string(204, 24 + i * 32, f(s))).join(''),
      `An example of one rule f for all strings: leave out every 0. Both ${and(from)} become 11. No string with a 0 in it is ever reached. Both are allowed.`];
  }
  if (show === 'right') {
    if (!ALL.every((s) => agree(f, s)) || new Set(ALL.map(hasOne)).size < 2) refuse('reduce')('this rule does not give the same answers');
    return [320, 28 + ALL.length * 32, `For each x the answer of A, and the answer of B for f(x). ${said(f, ALL)}.`, head(16) + ALL.map((s, i) => line(f, 24 + i * 32)(s)).join(''),
      'An example that meets the condition. A asks: is there a 1 in the string? B asks: is the first bit 1? The rule f leaves out every 0. In each row the two answers are the same.'];
  }
  const parts = [['leaves x as it is', RULES.same, ['10', '01', '00'], true], ['puts a 1 in front', RULES.oneInFront, ['10', '01', '00'], false]];
  for (const [t, g, l, lost] of parts) { const bad = l.filter((s) => !agree(g, s)); if (!bad.length || bad.length === l.length || bad.some((s) => hasOne(s) !== lost)) refuse('reduce')(`the rule that ${t} must fail in one way only`); }
  const top = (i) => i * 142;
  return [320, 280, parts.map(([t, g, l]) => `The rule ${t}. ${said(g, l)}.`).join(' '), parts.map(([t, g, l], i) => text(8, top(i) + 14, `not allowed: f ${t}`, 'num', 'start') + head(top(i) + 34) + l.map((s, j) => line(g, top(i) + 40 + j * 32)(s)).join('')).join(''),
    'Two rules that the definition refuses, for the same questions A and B. The first one turns a yes into a no. The second one turns a no into a yes. One such row is enough to refuse a rule.'];
}

// Which way the theorem goes. The letters are read from the Lean.
function ways(p, lean) {
  const m = lean.replace(/\s+/g, ' ').replace(/ := by.*$/, '').trim().match(/PolyTimeManyOneReduces (\p{L}) (\p{L})\) \(\w+ : (\p{L}) ∈ (N?P)\) : (\p{L}) ∈ \4$/u);
  if (!m) refuse('ways')('“PolyTimeManyOneReduces A B”, one condition “∈ P” or “∈ NP” and the same as conclusion are not in this Lean');
  const [, a, b, given, cls, got] = m; if (a === b || given === got) refuse('ways')('the letters must differ');
  const box = (y, known, end) => cell(12, y, 60, 34, a, known === a ? 'in' : 'off') + cell(136, y, 60, 34, b, known === b ? 'in' : 'off') + arrow(78, y + 17, 130) + text(104, y + 10, 'f') + text(known === a ? 42 : 166, y + 50, `in ${cls}`, 'num') + end.map((s, i) => text(206, y + 13 + i * 17, s, i ? '' : 'num', 'start')).join('');
  return [320, 150, `${a} reduces to ${b}. If ${given} is in ${cls}, the theorem says that ${got} is in ${cls}. If only ${got} is in ${cls}, it says nothing about ${given}.`,
    box(8, given, ['the theorem:', `${got} is in ${cls}`]) + '<path class="off" d="M4 72 H316"/>' + box(84, got, ['the theorem', `says nothing`]),
    `The arrow f turns a question of ${a} into a question of ${b}. Above, ${given} is known to be in ${cls}, and the theorem speaks about ${got}. Below, only ${got} is known to be in ${cls}. Then the theorem says nothing about ${given}.`];
}
/** B asks: does this number, written in bits, have a divisor other than 1 and itself? A asks it for the string read from right to left. */
const value = (s) => parseInt(s, 2), turned = (s) => [...s].reverse().join('');
/** The certificates that the checker of B accepts for y: the divisors. They are not longer than y. */
export const accepted = (y) => upTo(Math.max(value(y) - 2, 0)).map((i) => i + 2).filter((w) => value(y) % w === 0);
function carry(_, lean) {
  need('carry', lean, 'PolyTimeManyOneReduces A B', 'B ∈ NP) : A ∈ NP');
  const [good, bad] = ['0011', '1011'].map((x) => ({ x, y: turned(x), n: value(turned(x)), all: accepted(turned(x)) })), w = good.all.find((v) => v % 2), bits = w.toString(2);
  if (!good.all.length || bad.all.length || bits.length > good.y.length) refuse('carry')('one string needs a certificate, and the other must have none');
  const top = ({ x, y, n }, at) => text(8, at + 18, 'x', 'num', 'start') + row(26, at, [...x], 'in', 20) + arrow(118, at + 13, 160) + text(138, at + 6, 'f') + row(166, at, [...y], 'in', 20) + text(262, at + 18, `= ${n}`, 'num', 'start');
  return [320, 214, `A yes: f turns ${good.x} into ${good.y}, the number ${good.n}. The certificate ${bits} is the divisor ${w}. A no: f turns ${bad.x} into ${bad.y}, the number ${bad.n}, which has no such divisor.`,
    text(8, 16, 'a yes', 'num', 'start') + top(good, 26) + text(8, 82, 'w', 'num', 'start') + row(26, 64, [...bits], 'hit', 20) + text(82, 82, `= ${w}, and ${n3(good.n, w)}: accepted`, '', 'start')
    + '<path class="off" d="M4 106 H316"/>' + text(8, 130, 'a no', 'num', 'start') + top(bad, 140) + text(8, 196, `no number from 2 to ${bad.n - 1} divides ${bad.n}: all refused`, '', 'start'),
    `An example. B asks: has the number a divisor other than 1 and itself? A asks this for the string read from right to left. So f turns the string round. A certificate w is a divisor, written in bits.`];
}
const n3 = (n, w) => `${n} = ${w} · ${n / w}`;
export const reductions = { rewrite: { needs: ['input'], draw: rewrite }, reduce: { needs: ['show'], shows: ['rule', 'right', 'wrong'], draw: reduce }, ways: { needs: [], draw: ways }, carry: { needs: [], draw: carry } };
