// node --test scripts/     The pictures about NP with “or” and “and”: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { HINTS, KEYS, PROBLEMS, STRINGS, branch, cut, mix, onlyTwo, orand, part } from './pictures/orand.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(orand, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

const words = (n) => (n ? words(n - 1).flatMap((w) => (w.length === n - 1 ? [w, `${w}0`, `${w}1`] : [w])) : ['']);
test('the certificates for “or” go where the Lean sends them, and an empty one is refused', () => {
  const s = source('PNP/Union.lean'); assert.ok(s.includes('| [] => false | false :: w => R₁ (a.1, w) | true :: w => R₂ (a.1, w)')); const seen = []; const f = branch((w) => seen.push(`A${w}`) > 0, (w) => seen.push(`B${w}`) > 0);
  assert.equal(f(''), false); HINTS.forEach(f); assert.deepEqual(seen, HINTS.map((w) => (w[0] === '0' ? 'A' : 'B') + w.slice(1))); assert.equal(words(5).length, 63);
});
test('without the cut a certificate that is too long tricks the checker, and with it none does', () => {
  assert.ok(source('PNP/ClosureTest.lean').includes('a.2.length == 2')); assert.ok(source('PNP/ClosureNP.lean').includes('R (f a.1, a.2.take (p.eval (f a.1).length))')); assert.ok(source('PNP/UnionAttack.lean').includes('⟨[false, true, true], by decide, rfl⟩'));
  assert.ok(!['', '0', '1'].some(onlyTwo), 'nothing that counts is accepted'); assert.ok(branch(onlyTwo, () => false)('011')); assert.ok(!words(7).some(branch(cut(1, onlyTwo), () => false)));
});
test('two certificates in one come out again, as in the Lean', () => {
  const s = source('PNP/Intersection.lean'); assert.ok(s.includes('(a.1.flatMap fun b => [false, b]) ++ a.2.flatMap fun b => [true, b]')); assert.ok(s.includes('| m :: b :: w => if m = t then b :: part t w else part t w'));
  for (const u of words(3)) for (const v of words(3)) { assert.equal(part('0', mix(u, v)), u); assert.equal(part('1', mix(u, v)), v); } assert.equal(mix(...KEYS), '010011');
});
test('the test problems are those of the Lean, and “or” gives a third one', () => {
  assert.ok(source('PNP/UnionAttack.lean').includes('(fun x : List Bool => x == [true] || x == [false]) ≠ (fun x => x == [true])')); const { A, B } = PROBLEMS; for (const w of words(4)) { assert.equal(A(w), w === '1'); assert.equal(B(w), w === '0'); } assert.deepEqual(STRINGS.map((s) => A(s) || B(s)), [true, true, false, false]);
});
test('another claim has another picture, or none', () => {
  no('truth', 'A x && B x', 'A x && !B x'); no('fork', 'A x || B x) ∈ NP', 'A x || B x) ∈ P'); no('toolong', '||', '^^'); no('twokeys', '&&', '||'); no('testpair', '(hB : B ∈ NP)', '(hB : B ∈ P)');
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(orand).sort());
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
