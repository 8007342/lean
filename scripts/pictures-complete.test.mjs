// node --test scripts/     The pictures about NP-complete problems: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { ALWAYS, RULES, complete, completeness } from './pictures/complete.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(completeness, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

test('NP-complete needs both halves, as in the Lean', () => {
  assert.ok(source('Defs/NPComplete.lean').includes('B ∈ NP ∧ NPHard B')); assert.deepEqual([[1, 1], [1, 0], [0, 1], [0, 0]].map(([a, b]) => Boolean(complete(a, b))), [true, false, false, false]);
});
test('the two constant problems are those of the Lean, and no rule turns the first into the second', () => {
  const s = source('PNP/Test.lean'); assert.match(s, /def emptyLanguage : DecisionProblem := fun _ => false/); assert.match(s, /def universalLanguage : DecisionProblem := fun _ => true/);
  assert.ok(source('PNP/FastTest.lean').includes('theorem emptyLanguage_not_npComplete : ¬ NPComplete emptyLanguage')); for (const [, f] of RULES) for (const x of ['', '0', '1', '011']) assert.notEqual(ALWAYS.yes(x), ALWAYS.no(f(x)));
});
test('another claim has another picture, or none', () => {
  no('manyone', 'PolyTimeManyOneReduces A B', 'PolyTimeManyOneReduces B A'); no('halves', '∧', '∨'); no('never', 'NPComplete B)', 'B ∈ NP)'); no('relay', 'P = NP', 'P ≠ NP'); no('twocases', '↔', '→');
  no('sameset', 'PolyTimeManyOneReduces A B', 'PolyTimeManyOneReduces B A'); no('handon', 'PolyTimeManyOneReduces B C', 'PolyTimeManyOneReduces C B');
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(completeness).sort());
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
