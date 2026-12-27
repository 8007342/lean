// Pictures for the cards about NP-complete problems (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: what can be computed is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption].
import { cell, refuse, text } from './base.mjs';
import { arrow, need, row } from './machines.mjs';
import { arrow as slanted } from './spin.mjs';

const yes = (v) => (v ? 'yes' : 'no'), GIVEN = '(hB : NPComplete B)', FIRST = '(B ∈ P ↔ P = NP)', SECOND = '(∀ A : DecisionProblem, A ∈ NP ↔ PolyTimeManyOneReduces A B)', THIRD = '(∀ C ∈ NP, PolyTimeManyOneReduces B C → NPComplete C)';
/** NP-complete, from its two halves. */
export const complete = (inNP, hard) => inNP && hard;
/** `universalLanguage` and `emptyLanguage` of lean/LeanBoard/PNP/Test.lean, and some rules that might turn the first into the second. */
export const ALWAYS = { yes: () => true, no: () => false };
export const RULES = [['leaves x as it is', (s) => s], ['leaves out every 0', (s) => s.replaceAll('0', '')], ['puts a 1 in front', (s) => `1${s}`]];

function manyone(_, lean) {
  need('manyone', lean, '∀ A ∈ NP, PolyTimeManyOneReduces A B'); const y = [30, 80, 130], sub = ['₁', '₂', '₃'];
  return [320, 186, 'Three problems of NP, A₁, A₂ and A₃. From each an arrow goes to the one problem B. The arrows have different rules, f₁, f₂ and f₃.', text(6, 18, 'problems in NP', 'num', 'start') + y.map((t, i) => cell(14, t, 68, 34, `A${sub[i]}`, 'in') + slanted([88, t + 17], [214, 84 + i * 13], 'line strong') + text(120, [44, 88, 150][i], `f${sub[i]}`)).join('') + cell(220, 74, 80, 46, 'B', 'hit') + text(48, 180, 'and all others'),
    'Three problems of NP, in the place of all of them. Each has its own rule that turns its questions into questions of B. All arrows go to B.'];
}
function halves(_, lean) {
  need('halves', lean, 'B ∈ NP ∧ NPHard B'); const rows = [[true, true], [true, false], [false, true], [false, false]], C = [52, 144, 252];
  return [320, 192, rows.map(([a, b]) => `In NP: ${yes(a)}. NP-hard: ${yes(b)}. NP-complete: ${yes(complete(a, b))}`).join('. ') + '.', ['in NP?', 'NP-hard?', 'NP-complete?'].map((s, i) => text(C[i], 18, s, 'num')).join('') + rows.map(([a, b], i) => [a, b, complete(a, b)].map((v, j) => cell(C[j] - 28, 30 + 40 * i, 56, 28, yes(v), v ? 'in' : 'off')).join('') + text(200, 50 + 40 * i, '→')).join(''),
    'All four cases. A problem is NP-complete only in the first one, when it has both halves.'];
}
function never(_, lean) {
  need('never', lean, GIVEN); const x = '011'; if (RULES.some(([, f]) => ALWAYS.yes(x) === ALWAYS.no(f(x)))) refuse('never')('no rule may give the same answer');
  return [320, 186, RULES.map(([t, f]) => `The rule ${t}: ${x} becomes ${f(x)}. The first problem says ${yes(ALWAYS.yes(x))}, the second says ${yes(ALWAYS.no(f(x)))}`).join('. ') + '.', text(8, 16, 'x', 'num', 'start') + text(136, 16, 'f(x)', 'num', 'start') + text(272, 16, 'answers', 'num') + RULES.map(([t, f], i) => row(8, 24 + 54 * i, [...x], 'in', 22) + arrow(88, 37 + 54 * i, 126) + row(136, 24 + 54 * i, [...f(x)], 'in', 22) + text(272, 42 + 54 * i, `${yes(ALWAYS.yes(x))} ≠ ${yes(ALWAYS.no(f(x)))}`, 'num') + text(8, 68 + 54 * i, `f ${t}`, '', 'start')).join(''),
    'The problem that always says no is in NP, but it is not NP-complete. The problem that always says yes does not reduce to it. Whatever a rule f makes of x, a yes would become a no.'];
}
function relay(_, lean) {
  need('relay', lean, GIVEN, FIRST);
  return [320, 176, 'A question of A goes by a rule f to a question of B. The fast machine for B answers it. The answer is also the answer for A. All steps are fast, so A is fast.', cell(8, 22, 104, 38, 'question of A', 'in') + arrow(118, 41, 196) + text(156, 32, 'f, fast') + cell(204, 22, 108, 38, 'question of B', 'in') + slanted([258, 64], [258, 106], 'line strong') + text(250, 90, 'machine for B, fast', '', 'end') + cell(204, 110, 108, 38, 'answer', 'hit') + '<path class="line" d="M198 129 H118 M124 125 L118 129 L124 133"/>' + cell(8, 110, 104, 38, 'same answer', 'hit') + text(160, 168, 'and so for every A in NP'),
    'If B is fast: any question of a problem A in NP becomes a question of B, and the machine for B answers it. Both parts take polynomial time, so A is in P.'];
}
function twocases(_, lean) {
  need('twocases', lean, GIVEN, FIRST); const dot = (x, y) => `<g class="dot"><circle cx="${x}" cy="${y}" r="5"/></g>`;
  return [320, 206, 'Left, if P and NP are equal: one box for both, with B in it. Right, if they differ: a box P inside a larger box NP, and B is in NP but outside P.', text(76, 18, 'if P = NP', 'num') + '<rect class="in" x="8" y="30" width="136" height="134" rx="8"/>' + text(76, 54, 'P = NP') + dot(68, 112) + text(84, 117, 'B', 'num') + text(244, 18, 'if P ≠ NP', 'num') + '<rect class="out" x="176" y="30" width="136" height="134" rx="8"/><rect class="in" x="186" y="86" width="66" height="68" rx="8"/>' + text(196, 54, 'NP') + text(219, 124, 'P') + dot(276, 82) + text(292, 87, 'B', 'num') + text(160, 192, 'nobody knows which one is right'),
    'The two cases that the theorem allows for an NP-complete B. If P and NP are equal, B is in P. If they differ, B is not in P. The theorem does not say which case is true.'];
}
function sameset(_, lean) {
  need('sameset', lean, GIVEN, SECOND);
  return [320, 186, 'A box NP with three problems in it. From A₁ and A₂ arrows go to B. Outside of the box is a problem X, and no arrow goes from it to B.', '<rect class="out" x="4" y="26" width="220" height="150" rx="10"/>' + text(20, 18, 'NP', 'num', 'start') + cell(18, 42, 50, 34, 'A₁', 'in') + cell(18, 122, 50, 34, 'A₂', 'in') + cell(148, 80, 60, 40, 'B', 'hit') + slanted([72, 60], [142, 92], 'line strong') + slanted([72, 138], [142, 108], 'line strong') + cell(252, 82, 50, 34, 'X', 'off') + text(277, 140, 'not in NP') + text(277, 158, 'no arrow'),
    'Every problem in NP has an arrow to B: it reduces to B. A problem X outside of NP has none. So “in NP” and “reduces to B” say the same.'];
}
function handon(_, lean) {
  need('handon', lean, GIVEN, THIRD);
  return [320, 150, 'Three boxes: A, any problem in NP, then B, then C. An arrow f goes from A to B, and an arrow g from B to C. Below, an arrow goes from A to C: first f, then g.', text(40, 18, 'any in NP', 'num') + text(160, 18, 'NP-complete', 'num') + text(280, 18, 'in NP', 'num') + cell(10, 28, 60, 40, 'A', 'in') + cell(130, 28, 60, 40, 'B', 'hit') + cell(250, 28, 60, 40, 'C', 'hit') + arrow(76, 48, 124) + text(100, 40, 'f') + arrow(196, 48, 244) + text(220, 40, 'g') + '<path class="line strong" d="M40 74 V108 H280 V80"/><path class="line strong" d="M276 86 L280 78 L284 86"/>' + text(160, 100, 'first f, then g') + text(160, 136, 'the questions of B become questions of C'),
    'If B reduces to C, every A in NP reduces to C by way of B. C is in NP too, so C is NP-complete. The arrow g must go from B to C.'];
}
export const completeness = Object.fromEntries(Object.entries({ manyone, halves, never, relay, twocases, sameset, handon }).map(([k, draw]) => [k, { needs: [], draw }]));
