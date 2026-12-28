// Pictures for the cards about SAT (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: what can be computed is computed, and a picture that is not about the Lean of its card stops the build.
// The formula, the names and the code are those of lean/LeanBoard/PNP/SATTest.lean. Each type gives [width, height, text alternative, drawing, caption].
import { and, cell, refuse, text, upTo } from './base.mjs';
import { arrow, need, row } from './machines.mjs';

/** Three variables with their names, and (x or not y) and (y or z): each literal is [variable, sign]. */
export const NAMES = { x: '0', y: '1', z: '10' };
export const FORMULA = [[['x', 1], ['y', 0]], [['y', 1], ['z', 1]]];
export const word = ([v, s]) => (s ? v : `not ${v}`), yes = (v) => (v ? 'yes' : 'no');
/** The signs: a bit, "," for the end of a literal, ";" for the end of a clause. Each takes two bits. */
export const BITS = { 0: '00', 1: '01', ',': '10', ';': '11' };
export const literalSigns = ([v, s]) => [...NAMES[v], String(s), ','], clauseSigns = (c) => [...c.flatMap(literalSigns), ';'], signs = (f) => f.flatMap(clauseSigns);
export const code = (f) => signs(f).map((t) => BITS[t]).join('');
/** The clauses under a choice: `name` says whether the variable with this name is true. */
export const clauseTrue = (name) => (c) => c.some(([v, s]) => name(NAMES[v]) === Boolean(s));
/** Whether some choice makes the formula true. */
export const CHOICES = upTo(8).map((n) => ({ x: Boolean(n & 4), y: Boolean(n & 2), z: Boolean(n & 1) }));
const byName = (c) => (n) => c[Object.keys(NAMES).find((v) => NAMES[v] === n)];
export const holds = (f, c) => f.every(clauseTrue(byName(c))), satisfiable = (f) => CHOICES.some((c) => holds(f, c));
/** The names that a certificate lists: a mark stands in front of each. What stands before the first mark is ignored, and so is one last bit. */
export function listed(w) { const out = []; for (let i = 0; i + 1 < w.length; i += 2) { if (w[i] === '1') out.push(''); else if (out.length) out[out.length - 1] += w[i + 1]; } return out; }

function satnames(_, lean) {
  need('satnames', lean, 'VarName := List Bool'); const v = Object.keys(NAMES);
  return [320, 114, `${v.map((x) => `The name of ${x} is ${NAMES[x]}`).join('. ')}.`, text(24, 18, 'variable', 'num', 'start') + text(160, 18, 'its name', 'num', 'start') + v.map((x, i) => cell(38, 26 + 30 * i, 30, 26, x, 'hit') + arrow(80, 39 + 30 * i, 146) + row(160, 26 + 30 * i, [...NAMES[x]], 'in')).join(''),
    'The three variables of our examples. The letters x, y and z are only for us. In the Lean there are only the names.'];
}
function satliteral(_, lean) {
  need('satliteral', lean, 'name : VarName', 'positive : Bool'); const l = [['y', 1], ['y', 0]];
  return [320, 88, l.map((a) => `The literal “${word(a)}” has the name ${NAMES[a[0]]} and the sign ${a[1]}`).join('. ') + '.', text(48, 18, 'literal', 'num') + text(168, 18, 'name', 'num') + text(260, 18, 'sign', 'num') + l.map((a, i) => cell(12, 26 + 30 * i, 72, 26, word(a), 'hit') + arrow(94, 39 + 30 * i, 142) + cell(156, 26 + 30 * i, 24, 26, NAMES[a[0]], 'in') + cell(248, 26 + 30 * i, 24, 26, String(a[1]), 'in')).join(''),
    'The two literals with the variable y. The name is the same, 1, and only the sign is different.'];
}
const boxes = (c, x, y, cls = 'in') => cell(x, y, 56, 28, word(c[0]), cls) + text(x + 72, y + 19, 'or') + cell(x + 88, y, 56, 28, word(c[1]), cls);
function satformula({ show }, lean) {
  if (show === 'clause') { need('satformula', lean, 'Clause := List Literal'); return [320, 46, `A clause with two literals: ${FORMULA[0].map(word).join(', ')}.`, boxes(FORMULA[0], 88, 8), 'A clause with two literals. It is read as “x or not y”.']; }
  if (show !== 'formula') refuse('satformula')('"show" is clause or formula'); need('satformula', lean, 'CNF := List Clause');
  return [320, 108, `Two clauses, joined by “and”: ${FORMULA.map((c) => c.map(word).join(' or ')).join('; ')}.`, FORMULA.map((c, i) => `<rect class="out" x="76" y="${4 + 62 * i}" width="168" height="40" rx="8"/>` + boxes(c, 88, 10 + 62 * i)).join('') + text(160, 60, 'and', 'num'), 'The formula of our examples: “x or not y”, and “y or z”. It is a list of two clauses.'];
}
function satcases(_, lean) {
  need('satcases', lean, 'v l.name = l.positive'); const all = [1, 0].flatMap((v) => [1, 0].map((s) => [v, s])), C = [60, 160, 262];
  return [320, 162, all.map(([v, s]) => `y is ${v ? 'true' : 'false'}: the literal “${word(['y', s])}” is ${v === s ? 'true' : 'false'}`).join('. ') + '.', ['value of y', 'literal', 'is it true?'].map((s, i) => text(C[i], 18, s, 'num')).join('') + all.map(([v, s], i) => cell(C[0] - 28, 28 + 32 * i, 56, 26, v ? 'true' : 'false', 'off') + cell(C[1] - 32, 28 + 32 * i, 64, 26, word(['y', s]), 'off') + cell(C[2] - 28, 28 + 32 * i, 56, 26, yes(v === s), v === s ? 'hit' : 'off')).join(''),
    'All four cases for the variable y. A literal is true when the value of the variable agrees with the sign.'];
}
function satchoice(_, lean) {
  need('satchoice', lean, '∀ c ∈ φ, ∃ l ∈ c, l.IsTrue v'); const show = [{ x: false, y: true, z: false }, { x: false, y: false, z: true }], at = (v, c) => v[c[0]] === Boolean(c[1]);
  if (holds(FORMULA, show[0]) || !holds(FORMULA, show[1])) refuse('satchoice')('the first choice must fail, and the second must not');
  const say = (v) => `only ${Object.keys(v).find((k) => v[k])} is true`;
  return [320, 214, show.map((v) => `If ${say(v)}: ${FORMULA.map((c, j) => `clause ${j + 1} is ${clauseTrue(byName(v))(c) ? 'true' : 'false'}`).join(', ')}`).join('. ') + '.', show.map((v, i) => text(8, 18 + 108 * i, say(v), 'num', 'start') + FORMULA.map((c, j) => c.map((l, k) => cell(8 + 88 * k, 28 + 108 * i + 34 * j, 56, 28, word(l), at(v, l) ? 'hit' : 'off') + (k ? '' : text(80, 47 + 108 * i + 34 * j, 'or'))).join('') + text(172, 47 + 108 * i + 34 * j, clauseTrue(byName(v))(c) ? 'has a true literal' : 'has none', '', 'start')).join('')).join(''),
    'Two choices for one formula. True literals are filled. With the first choice a clause has none, so the formula is false. With the second it is true.'];
}
function satall(_, lean) {
  need('satall', lean, '∃ v : VarName → Bool, φ.IsTrue v'); const good = CHOICES.filter((c) => holds(FORMULA, c)).length, C = [30, 70, 110, 180, 270];
  return [320, 26 + 8 * 24, `The eight choices for x, y and z. With ${good} of them the formula is true.`, ['x', 'y', 'z', 'formula'].map((s, i) => text(C[i], 18, s, 'num')).join('') + CHOICES.map((c, i) => ['x', 'y', 'z'].map((v, j) => cell(C[j] - 16, 26 + 24 * i, 32, 21, c[v] ? '1' : '0', 'off')).join('') + cell(C[3] - 28, 26 + 24 * i, 56, 21, holds(FORMULA, c) ? 'true' : 'false', holds(FORMULA, c) ? 'hit' : 'off')).join('') + text(218, 40, `${good} of 8`, 'num', 'start') + text(218, 60, 'One is enough.', '', 'start'),
    `All eight choices for the three variables of our formula. 1 is true and 0 is false. With ${good} of them the formula is true, so it is satisfiable.`];
}
const SIGNS = [['0', 'the bit 0'], ['1', 'the bit 1'], [',', 'end of a literal'], [';', 'end of a clause']];
function satsigns({ show }, lean) {
  if (!['signs', 'bits'].includes(show)) refuse('satsigns')('"show" is signs or bits'); const b = show === 'bits'; if (b) need('satsigns', lean, '| .bit b => [false, b] | .endLiteral => [true, false] | .endClause => [true, true]'); else need('satsigns', lean, '| bit (b : Bool) | endLiteral | endClause');
  return [320, 126, SIGNS.map(([s, t]) => `${t[0].toUpperCase()}${t.slice(1)}${b ? `: ${BITS[s]}` : ''}`).join('. ') + '.', SIGNS.map(([s, t], i) => cell(12, 4 + 30 * i, 28, 26, s, i > 1 ? 'hit' : 'in') + text(52, 22 + 30 * i, t, '', 'start') + (b ? arrow(176, 17 + 30 * i, 226) + row(240, 4 + 30 * i, [...BITS[s]], 'off') : '')).join(''),
    b ? 'The four signs, and the two bits for each. In our drawings a comma ends a literal, and a semicolon ends a clause.' : 'The four signs. In our drawings we write a comma for the end of a literal, and a semicolon for the end of a clause.'];
}
const tape = (list, x, y, w = 24, under = false) => list.map((s, i) => cell(x + i * (w + 2), y, w, 26, s, s === ',' || s === ';' ? 'hit' : 'in') + (under ? text(x + i * (w + 2) + w / 2, y + 42, BITS[s]) : '')).join('');
function satcode({ show }, lean) {
  const c = FORMULA[0], z = ['z', 1], f = FORMULA;
  if (show === 'literal') { need('satcode', lean, 'l.name.map .bit ++ [.bit l.positive, .endLiteral]'); return [320, 92, `The literal z: ${literalSigns(z).join(' ')}. The literal not z: ${literalSigns(['z', 0]).join(' ')}.`, [z, ['z', 0]].map((l, i) => text(12, 36 + 34 * i, word(l), 'num', 'start') + tape(literalSigns(l), 90, 18 + 34 * i)).join('') + text(115, 12, 'name') + text(154, 12, 'sign') + text(204, 12, 'end'), 'The literals “z” and “not z”. First the name 10, then the sign, then the end of the literal.']; }
  if (show === 'clause') { need('satcode', lean, 'c.flatMap Literal.tokens ++ [.endClause]'); return [320, 52, `The clause ${c.map(word).join(' or ')}: ${clauseSigns(c).join(' ')}.`, tape(clauseSigns(c), 60, 20) + text(99, 12, word(c[0]), 'num') + text(177, 12, word(c[1]), 'num'), 'The clause “x or not y”. Its two literals stand one after the other, then comes the end of the clause.']; }
  need('satcode', lean, show === 'formula' ? 'φ.flatMap Clause.tokens' : 'φ.tokens.flatMap Token.bits'); if (!['formula', 'bits'].includes(show)) refuse('satcode')('"show" is literal, clause, formula or bits'); const b = show === 'bits', n = signs(f).length;
  return [320, b ? 140 : 88, `The code of the formula: ${b ? code(f) : signs(f).join(' ')}.`, f.map((d, i) => tape(clauseSigns(d), 6, 6 + i * (b ? 66 : 40), 36, b)).join(''),
    b ? `The whole code of our formula: ${n} signs, so ${code(f).length} bits. The second row goes on where the first one ends.` : `The ${n} signs of our formula, “x or not y” and “y or z”. The second row goes on where the first one ends.`];
}
/** Strings and what SAT says about them: [string, what it is, the formula or nothing]. The tests of the Lean file have the same kinds of string. */
export const STRINGS = [['000110', 'x, but its clause has no end', null], ['', 'no clause at all', []], ['11', 'one empty clause', [[]]], [code([[['x', 1]]]), 'x', [[['x', 1]]]], [code([[['x', 1]], [['x', 0]]]), 'x and not x', [[['x', 1]], [['x', 0]]]]];
function satanswers(_, lean) {
  need('satanswers', lean, 'decide (∃ φ : CNF, φ.encode = x ∧ φ.Satisfiable)');
  return [320, 26 + STRINGS.length * 44, STRINGS.map(([s, t, f]) => `${s || 'The empty string'}, ${t}: ${yes(f && satisfiable(f))}`).join('. ') + '.', text(8, 18, 'string', 'num', 'start') + text(282, 18, 'SAT', 'num') + STRINGS.map(([s, t, f], i) => text(8, 40 + 44 * i, s || '(empty)', 'num', 'start') + text(8, 58 + 44 * i, t, '', 'start') + cell(254, 30 + 44 * i, 56, 26, yes(f && satisfiable(f)), f && satisfiable(f) ? 'hit' : 'off')).join(''),
    'Five strings and the answer of SAT. The first is no code. The second is the formula without clauses. The last formula contradicts itself.'];
}
/** Certificates for the formula, as the checker of our proof reads them. */
export const CERTIFICATES = ['1001', '0110', '100100'], shownNames = (w) => and(listed(w).map((n) => Object.keys(NAMES).find((v) => NAMES[v] === n) ?? (n ? `the name ${n}` : 'the empty name')));
export const accepted = (w) => FORMULA.every(clauseTrue((n) => listed(w).includes(n)));
function satcert(_, lean) {
  need('satcert', lean, 'SAT ∈ NP'); const show = (w) => w.match(/../g).map((p) => (p === '10' ? '▸' : p[1]));
  return [320, 26 + CERTIFICATES.length * 38, CERTIFICATES.map((w) => `The certificate ${w} lists ${shownNames(w)}: ${yes(accepted(w))}`).join('. ') + '.', text(8, 18, 'certificate', 'num', 'start') + text(120, 18, 'true variables', 'num', 'start') + text(284, 18, 'accepted', 'num') + CERTIFICATES.map((w, i) => row(8, 28 + 38 * i, show(w), 'in', 28) + text(120, 46 + 38 * i, `only ${shownNames(w)}`, '', 'start') + cell(256, 28 + 38 * i, 56, 26, yes(accepted(w)), accepted(w) ? 'hit' : 'off')).join(''),
    'Three certificates for our formula. The mark ▸ is 10 and stands in front of each name. What stands before the first mark is ignored.'];
}
function sathalves(_, lean) {
  need('sathalves', lean, 'SAT ∈ NP');
  return [320, 146, 'Two boxes. Above: SAT is in NP, this theorem. Below, with a dashed line: every problem in NP reduces to SAT, not proved here.', '<rect class="in" x="8" y="6" width="304" height="58" rx="8"/>' + text(160, 30, 'SAT is in NP', 'num') + text(160, 50, 'this theorem') + '<rect class="out" x="8" y="80" width="304" height="58" rx="8"/>' + text(160, 104, 'every problem in NP reduces to SAT', 'num') + text(160, 124, 'not said and not proved here'),
    'The two halves of the theorem of Cook and Levin. The easy one is claimed here, and the hard one is not.'];
}
export const sat = Object.fromEntries(Object.entries({ satnames, satliteral, satformula, satcases, satchoice, satall, satsigns, satcode, satanswers, satcert, sathalves }).map(([k, draw]) => [k, { needs: ['satformula', 'satsigns', 'satcode'].includes(k) ? ['show'] : [], draw }]));
