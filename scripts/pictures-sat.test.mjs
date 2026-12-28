// node --test scripts/     The pictures about SAT: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { BITS, CERTIFICATES, CHOICES, FORMULA, NAMES, STRINGS, accepted, code, holds, listed, sat, satisfiable, signs } from './pictures/sat.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(sat, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

const asLean = (b) => `[${[...b].map((x) => (x === '1' ? 'true' : 'false')).join(', ')}]`;
test('the formula, the names and the code are those of the Lean', () => {
  const s = source('PNP/SATTest.lean'), raw = readFileSync(join(ROOT, 'lean/LeanBoard/PNP/SATTest.lean'), 'utf8');
  for (const v of Object.keys(NAMES)) assert.ok(s.includes(`def var${v.toUpperCase()} : VarName := ${asLean(NAMES[v])}`), v);
  assert.ok(s.includes('def exampleFormula : CNF := [[⟨varX, true⟩, ⟨varY, false⟩], [⟨varY, true⟩, ⟨varZ, true⟩]]')); assert.deepEqual(FORMULA, [[['x', 1], ['y', 0]], [['y', 1], ['z', 1]]]);
  const block = raw.slice(raw.indexOf('example : exampleFormula.encode ='), raw.indexOf('] := rfl')).replace(/--.*$/gm, ''); assert.equal([...block.matchAll(/true|false/g)].map(([b]) => (b === 'true' ? '1' : '0')).join(''), code(FORMULA));
  assert.equal(signs(FORMULA).length, 15); assert.equal(code(FORMULA).length, 30); assert.deepEqual(BITS, { 0: '00', 1: '01', ',': '10', ';': '11' });
});
test('four of the eight choices are right, and SAT answers as in the Lean', () => {
  assert.equal(CHOICES.filter((c) => holds(FORMULA, c)).length, 4); assert.deepEqual(STRINGS.map(([, , f]) => Boolean(f && satisfiable(f))), [false, true, false, true, false]);
  const s = source('PNP/SATTest.lean'); assert.ok(s.includes('SAT [] = true') && s.includes('SAT [true, true] = false')); for (const [x, , f] of STRINGS) if (f) assert.equal(code(f), x);
});
test('a mark stands in front of a name, and what is before the first mark is ignored', () => {
  assert.deepEqual(CERTIFICATES.map(listed), [['1'], [''], ['10']]); assert.deepEqual(CERTIFICATES.map(accepted), [false, false, true]);
  assert.deepEqual(listed(''), []); assert.deepEqual(listed('011001'), ['1']); assert.deepEqual(listed('10010'), ['1']); assert.deepEqual(listed('1001100100'), ['1', '10']);
});
test('another claim has another picture, or none', () => {
  no('satchoice', '∃ l ∈ c', '∀ l ∈ c'); no('satcases', '=', '≠'); no('satall', '∃ v', '∀ v'); no('satanswers', '∧', '∨'); no('sathalves', '∈ NP', '∈ P'); no('satcert', '∈ NP', '∈ P');
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(sat).sort());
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
