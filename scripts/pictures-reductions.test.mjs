// node --test scripts/     The pictures about reductions: what they compute, what they refuse, and that they fit.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { RULES, accepted, firstBit, hasOne, reductions } from './pictures/reductions.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(reductions, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type, show) => drawn.find((x) => x.p.type === type && x.p.show === show), short = ['']; for (const s of short) if (s.length < 9) short.push(`${s}0`, `${s}1`);

test('the rule in the picture is a reduction for every string up to nine bits, and the other two are not', () => {
  assert.equal(short.length, 1023); const bad = (f, was) => short.filter((s) => hasOne(s) === was && firstBit(f(s)) !== was).length;
  assert.deepEqual([bad(RULES.leaveOut, true), bad(RULES.leaveOut, false)], [0, 0]);
  assert.ok(bad(RULES.same, true) > 0); assert.equal(bad(RULES.same, false), 0); assert.equal(bad(RULES.oneInFront, true), 0); assert.ok(bad(RULES.oneInFront, false) > 0);
  assert.ok(!short.some((s) => RULES.leaveOut(s) === '10'), 'not every string is reached'); assert.equal(RULES.leaveOut('011'), RULES.leaveOut('0110'));
});
test('equal answers have the sign =, and different ones ≠', () => {
  const n = (show, s) => of('reduce', show).svg.split(`>${s}</text>`).length - 1;
  assert.deepEqual([n('right', '='), n('right', '≠')], [6, 0]); assert.deepEqual([n('wrong', '='), n('wrong', '≠')], [4, 2]);
});
test('a condition in one direction only is refused', () => {
  const x = of('reduce', 'right'); assert.throws(() => cardPicture(x.p, x.text.replace('↔', '→')), /not in this Lean/); assert.throws(() => cardPicture({ type: 'reduce', show: 'rule' }, x.text.replace('∃ f : List Bool → List Bool', '')), /not in this Lean/);
  const r = of('rewrite'); assert.throws(() => cardPicture({ type: 'rewrite', input: '111' }, r.text), /must change/); assert.throws(() => cardPicture({ type: 'rewrite', input: '2' }, r.text), /two to five bits/);
});
test('the certificates in the picture are the divisors, and one string has none', () => {
  assert.deepEqual([accepted('1100'), accepted('1101'), accepted('1'), accepted('')], [[2, 3, 4, 6], [], [], []]);
  const { p, text, svg } = of('carry'); assert.match(svg, /= 3, and 12 = 3 · 4: accepted/); assert.match(svg, /no number from 2 to 12 divides 13/);
  for (const [a, b] of [['Reduces A B', 'Reduces B A'], ['A ∈ NP', 'A ∈ P']]) assert.throws(() => cardPicture(p, text.replace(a, b)), /not in this Lean/);
});
test('the direction and the class are read from the Lean', () => {
  const np = drawn.find((x) => x.p.type === 'ways' && x.id === 'reduction-to-np'); assert.match(np.svg, /If B is in NP, the theorem says that A is in NP\. If only A is in NP, it says nothing about B\./); assert.doesNotMatch(np.svg, /in P\b/);
  assert.throws(() => cardPicture(np.p, np.text.replace(': A ∈ NP', ': A ∈ P')), /not in this Lean/);
  const { text, p, svg } = drawn.find((x) => x.p.type === 'ways' && x.id === 'reduction-to-p'); assert.match(svg, /A reduces to B\. If B is in P, the theorem says that A is in P\./);
  assert.match(cardPicture(p, text.replace('Reduces A B', 'Reduces B A')), /B reduces to A\. If B is in P, the theorem says that A is in P\./, 'a wrong Lean gives another picture');
  assert.throws(() => cardPicture(p, text.replace(': A ∈ P', ': B ∈ P')), /must differ/);
});
test('each picture is only for its own Lean, every type and every choice is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(reductions).sort()); assert.ok(reductions.reduce.shows.every((s) => of('reduce', s)));
  for (const { id, n, p, svg } of drawn) {
    const where = `${id}, card ${n}, ${p.type}`, [, w, h] = svg.match(/viewBox="0 0 (\S+) (\S+)"/).map(Number); assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /not in this Lean/, where); assert.doesNotMatch(svg, /NaN|undefined/, where);
    for (const s of svg.match(/<figcaption>([\s\S]*)<\/figcaption>/)[1].split(/(?<=[.?!])\s+/)) assert.ok(s.split(/\s+/).length <= 25, `${where}: ${s}`);
    for (const [, x, y, a, b] of svg.matchAll(/<rect class="[^"]*" x="([^"]+)" y="([^"]+)" width="([^"]+)" height="([^"]+)"/g)) assert.ok(+x >= 0 && +x + +a <= w && +y >= 0 && +y + +b <= h, `${where}: a box at ${x}, ${y}`);
    for (const [, x, y, anchor, cls, s] of svg.matchAll(/<text x="([^"]+)" y="([^"]+)" text-anchor="(\w+)"(?: class="(\w+)")?>([^<]*)</g)) {
      const l = s.length * (cls === 'num' ? 7.4 : 6.8), from = anchor === 'start' ? +x : anchor === 'end' ? +x - l : +x - l / 2; assert.ok(from >= -1 && from + l <= w + 1 && +y <= h - 2, `${where}: “${s}” does not fit`);
    }
  }
});
