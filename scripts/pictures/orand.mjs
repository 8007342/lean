// Pictures for the cards about NP with "or" and "and" (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: every string and every answer is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption].
import { and, cell, refuse, text } from './base.mjs';
import { arrow, need, row } from './machines.mjs';
import { arrow as slanted } from './spin.mjs';

const OR = '(fun x => A x || B x) ∈ NP', AND = '(fun x => A x && B x) ∈ NP', GIVEN = '(hA : A ∈ NP) (hB : B ∈ NP)', yes = (v) => (v ? 'yes' : 'no'), name = (s) => s || 'the empty string';
/** The two test problems of `union_of_singletons`: the string is exactly 1, and it is exactly 0. */
export const PROBLEMS = { A: (s) => s === '1', B: (s) => s === '0' };
export const STRINGS = ['1', '0', '', '11'];
/** The checkers of lean/LeanBoard/PNP/{Union,ClosureNP}.lean: the first bit says whose certificate follows, and `cut` keeps `most` bits. */
export const branch = (a, b) => (w) => (w === '' ? false : w[0] === '0' ? a(w.slice(1)) : b(w.slice(1)));
export const cut = (most, check) => (w) => check(w.slice(0, most));
/** The case of `cut_is_needed`: a checker for A that accepts just the certificates with two bits, though only one bit is allowed. */
export const onlyTwo = (w) => w.length === 2;
/** `mix` and `part` of Intersection.lean: a mark before each bit, 0 for the first certificate and 1 for the second. */
export const mix = (u, v) => [...u].map((b) => `0${b}`).join('') + [...v].map((b) => `1${b}`).join('');
export const part = (t, w) => (w.length < 2 ? '' : (w[0] === t ? w[1] : '') + part(t, w.slice(2)));

function truth({ show }, lean) {
  need('truth', lean, show === 'or' ? OR : AND); const f = show === 'or' ? (a, b) => a || b : (a, b) => a && b, rows = [[true, true], [true, false], [false, true], [false, false]], C = [52, 128, 238], sign = show === 'or' ? '||' : '&&';
  return [320, 176, rows.map(([a, b]) => `A says ${yes(a)} and B says ${yes(b)}: A ${show} B says ${yes(f(a, b))}`).join('. ') + '.', ['A', 'B', `A ${show} B`].map((s, i) => text(C[i], 16, s, 'num')).join('') + rows.map(([a, b], i) => [a, b, f(a, b)].map((v, j) => cell(C[j] - 26, 26 + 36 * i, 52, 28, yes(v), v ? 'in' : 'off')).join('') + text(183, 46 + 36 * i, '→')).join(''),
    show === 'or' ? `All four cases. Look at the first one: if both say yes, “A or B” is yes too. In Lean “or” is written ${sign}.` : `All four cases. Only the first one gives a yes: there both say yes. In Lean “and” is written ${sign}.`];
}
function testpair({ show }, lean) {
  need('testpair', lean, GIVEN); const both = show === 'joined', { A, B } = PROBLEMS, cols = [['A', A], ['B', B], ...(both ? [['A or B', (s) => A(s) || B(s)], ['A and B', (s) => A(s) && B(s)]] : [])]; if (both) need('testpair', lean, OR, AND);
  const joined = STRINGS.map((s) => A(s) || B(s)); if ([A, B].some((f) => STRINGS.every((s, i) => f(s) === joined[i]))) refuse('testpair')('the union must be a new problem');
  const C = both ? [104, 158, 217, 284] : [150, 240];
  return [320, 176, STRINGS.map((s) => `For ${name(s)}: ${and(cols.map(([n, f]) => `${n} says ${yes(f(s))}`))}`).join('. ') + '.', text(8, 16, 'string', 'num', 'start') + cols.map(([n], i) => text(C[i], 16, n, 'num')).join('') + STRINGS.map((s, i) => (s ? row(8, 26 + 36 * i, [...s], 'in', 22) : text(8, 46 + 36 * i, 'empty', '', 'start')) + cols.map(([, f], j) => cell(C[j] - 22, 26 + 36 * i, 44, 28, yes(f(s)), f(s) ? 'in' : 'off')).join('')).join(''),
    both ? 'The same A and B. “A or B” is a new problem: its answers are not those of A, and not those of B. “A and B” is always no here.' : 'An example of two problems. A asks: is the string exactly 1? B asks: is it exactly 0? Each other string gets two answers no.'];
}
export const HINTS = ['0101', '101'];
function fork(_, lean) {
  need('fork', lean, OR); const who = (w) => { let to; branch((r) => { to = ['A', r]; }, (r) => { to = ['B', r]; })(w); return to; }, all = HINTS.map((w) => [w, ...who(w)]), y = [34, 126]; if (all.map((a) => a[1]).join('') !== 'AB') refuse('fork')('one certificate must go to each checker');
  return [320, 188, all.map(([w, to, r]) => `The certificate ${w} begins with ${w[0]}. Its rest ${r} goes to the checker of ${to}`).join('. ') + '.', text(4, 84, 'first bit?', 'num', 'start') + slanted([44, 68], [84, y[0] + 14], 'line strong') + slanted([44, 92], [84, y[1] + 12], 'line strong') + all.map(([w, to, r], i) => text(50, i ? 122 : 50, w[0], 'num') + row(92, y[i], [w[0]], 'hit', 22) + row(118, y[i], [...r], 'in', 22) + arrow(194, y[i] + 13, 226) + cell(230, y[i] - 7, 84, 40, `asks ${to}`, 'off') + text(92, y[i] + 46, `rest for ${to}: ${r}`, '', 'start')).join(''),
    'Two certificates for “A or B”. The first bit is new. If it is 0, the rest is for the checker of A. If it is 1, the rest is for the checker of B.'];
}
function toolong(_, lean) {
  need('toolong', lean, OR); const w = '011', most = 1, rest = w.slice(1), short = rest.slice(0, most), no = () => false, bad = branch(onlyTwo, no)(w), good = branch(cut(most, onlyTwo), no)(w); if (!bad || good || onlyTwo('0') || onlyTwo('1') || onlyTwo('')) refuse('toolong')('only the cut may stop this certificate');
  const line = (y, t, r, v) => text(8, y, t, 'num', 'start') + row(8, y + 10, [w[0]], 'hit', 22) + row(34, y + 10, [...r], 'in', 22) + (r.length < rest.length ? `<path class="line strong" d="M${35 + 24 * r.length} ${y + 6} V${y + 40}"/>` + row(40 + 24 * r.length, y + 10, [...rest.slice(r.length)], 'off', 22) : '') + arrow(100, y + 23, 140) + text(148, y + 28, `A’s checker says ${yes(v)}`, '', 'start');
  return [320, 150, `The certificate ${w}. Without the cut the checker of A gets ${rest} and says ${yes(bad)}. With the cut it gets ${short} and says ${yes(good)}.`, line(18, 'without a cut', rest, bad) + line(92, 'with the cut', short, good),
    `Why there is a cut. A allows certificates of ${most} bit at most. Its checker accepts all with two bits, and these do not count. Without the cut, one of them would trick us.`];
}
const lock = (x, y, t) => `<path class="line strong" d="M${x - 9} ${y} V${y - 10} A9 9 0 0 1 ${x + 9} ${y - 10} V${y}"/>` + `<rect class="in" x="${x - 17}" y="${y}" width="34" height="28" rx="4"/>` + text(x, y + 19, t, 'num');
export const KEYS = ['10', '1'];
function twokeys(_, lean) {
  need('twokeys', lean, AND); const [u, v] = KEYS, w = mix(u, v); if (part('0', w) !== u || part('1', w) !== v) refuse('twokeys')('the two certificates must come out again');
  const x0 = 88, out = (y, t, r) => text(8, y + 18, `for ${t}`, 'num', 'start') + row(64, y, [...r], 'in', 22) + arrow(64 + 24 * r.length + 8, y + 13, 190) + lock(214, y, t);
  return [320, 200, `One certificate ${w} holds two: ${u} for A and ${v} for B. In front of each bit is a mark, 0 for A and 1 for B. Both locks must open.`, text(8, 31, 'both in one', 'num', 'start') + [...w].map((b, i) => cell(x0 + 14 + 26 * i + 12 * Math.floor(i / 2), 14, 24, 26, b, i % 2 ? 'in' : 'hit')).join('') + text(x0 + 14, 60, 'mark, bit, mark, bit …', '', 'start') + out(92, 'A', u) + out(154, 'B', v) + text(246, 140, 'both must', 'num', 'start') + text(246, 158, 'open', 'num', 'start'),
    `Two keys for two locks. One certificate for “A and B” holds a certificate for A and one for B. The mark in front of each bit says whose it is.`];
}
export const orand = { truth: { needs: ['show'], shows: ['or', 'and'], draw: truth }, testpair: { needs: ['show'], shows: ['apart', 'joined'], draw: testpair }, ...Object.fromEntries(Object.entries({ fork, toolong, twokeys }).map(([k, draw]) => [k, { needs: [], draw }])) };
