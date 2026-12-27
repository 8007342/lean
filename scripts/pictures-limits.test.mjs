// node --test scripts/     The pictures about helicity and about friction that goes to 0: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { APART, helicity, limits, linking, rings, speed, twist } from './pictures/limits.mjs';
import { curl } from './pictures/spin.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(limits, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: code.claim }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type, show) => drawn.find((x) => x.p.type === type && x.p.show === show), near = (a, b, e = 1e-6) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`), test0 = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8');

test('the corkscrew has the helicity 2π and its mirror image −2π, and a flow in layers has 0', () => {
  near(helicity(twist(1)), 2 * Math.PI, 1e-5); near(helicity(twist(-1)), -2 * Math.PI, 1e-5); near(helicity(([, , z]) => [Math.sin(2 * Math.PI * z), 0, 0]), 0);
  for (const s of [1, -1]) { const x = [0.2, 0.7, 0.11]; curl(twist(s), x).forEach((v, i) => near(v, 2 * Math.PI * s * twist(s)(x)[i], 1e-5)); }
  assert.match(test0('Helicity/Test.lean'), /!₂\[Real\.sin \(2 \* Real\.pi \* x 2\), σ \* Real\.cos \(2 \* Real\.pi \* x 2\), 0\]/);
  assert.match(of('corkscrew').svg, /are 6\.28 and −6\.28\./);
  // The product is on this picture, so it is not for a Lean text with the square of the curl.
  assert.throws(() => cardPicture({ type: 'corkscrew' }, of('corkscrew').text.replaceAll('inner ℝ (v x t)', 'inner ℝ (curl (v · t) x)')), /not in this Lean/);
});
test('two linked rings have the number 1, turned round −1, and two that are apart 0', () => {
  const [a, b] = rings(1); near(Math.abs(linking(a, b)), 1, 0.01); near(linking(a, b), -linking(a, b.toReversed()), 1e-9); near(linking(...rings(2.5)), 0, 0.01);
  assert.match(of('links').svg, /not of a flow in this theorem/); assert.doesNotMatch(of('corkscrew').svg, /linked/);
});
test('the two distances of the layers are those of the Lean test', () => {
  for (const nu of [0, 0.005, 0.02, 0.1]) for (const t of [0, 0.4, 1]) { const f = 1 - Math.exp(-4 * Math.PI ** 2 * nu * t); near(APART.square(nu, t), f ** 2 / 2, 1e-12); near(APART.largest(nu, t), f, 1e-12); near(speed(nu, t)(0.25), 1 - f, 1e-12); }
  assert.match(test0('Inviscid/Test.lean'), /‖v x t - v₀ x t‖ \^ 2 = \(1 - fade nu t\) \^ 2 \/ 2/); assert.match(test0('Inviscid/Test.lean'), /Real\.exp \(-\(4 \* Real\.pi \^ 2 \* nu\) \* t\)/);
});
test('the C in the pictures is large enough for every viscosity, and the other one is not', () => {
  for (let i = 0; i <= 2000; i++) { const nu = (i / 2000) ** 2 * 5; assert.ok(APART.square(nu, 1) <= 780 * nu ** 2 + 1e-12, `${nu}`); assert.ok(APART.largest(nu, 1) <= 4.1 * Math.sqrt(nu) + 1e-12, `${nu}`); }
  assert.ok(APART.square(0.001, 1) > 200 * 0.001 ** 2); assert.ok(APART.largest(0.03, 1) > 2 * Math.sqrt(0.03));
});
test('the square and the largest difference are not mixed up, and one C needs the order of the Lean', () => {
  for (const type of ['layers', 'apart', 'rate']) { const [a, b] = ['square', 'largest'].map((s) => of(type, s)); assert.throws(() => cardPicture(a.p, b.text), /not in this Lean/, type); assert.throws(() => cardPicture(b.p, a.text), /not in this Lean/, type); }
  for (const show of ['square', 'largest']) for (const type of ['apart', 'rate']) { const x = of(type, show); assert.throws(() => cardPicture(x.p, x.text.replace('∃ C : ℝ, ∀ nu ≥ 0', '∀ nu ≥ 0, ∃ C : ℝ')), /not in this Lean/, type); }
  const space = of('apart', 'largest').text, one = { type: 'oneforall', letter: 'T', over: 'ν', examples: ['a', 'b', 'c'] };
  assert.match(cardPicture(one, space), /one T for every ν/); assert.throws(() => cardPicture(one, space.replace('∃ T > 0, (∀ nu ≥ 0, ∃ v p,', '(∀ nu ≥ 0, ∃ T > 0, ∃ v p,')), /not in this Lean/);
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(limits).sort());
  for (const { id, n, p, svg } of drawn) {
    const where = `${id}, card ${n}, ${p.type}`, [, w, h] = svg.match(/viewBox="0 0 (\S+) (\S+)"/).map(Number); assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /not in this Lean/, where); assert.doesNotMatch(svg, /NaN|undefined|Infinity/, where);
    for (const s of svg.match(/<figcaption>([\s\S]*)<\/figcaption>/)[1].split(/(?<=[.?!])\s+/)) assert.ok(s.split(/\s+/).length <= 25, `${where}: ${s}`);
    for (const [, d] of svg.matchAll(/ d="([^"]+)"/g)) for (const [, x, y] of d.matchAll(/[ML](-?[\d.]+) (-?[\d.]+)/g)) assert.ok(+x >= 0 && +x <= w && +y >= 0 && +y <= h, `${where}: a line at ${x}, ${y}`);
    for (const [, x, y, anchor, cls, s] of svg.matchAll(/<text x="([^"]+)" y="([^"]+)" text-anchor="(\w+)"(?: class="(\w+)")?>([^<]*)</g)) {
      const l = s.length * (cls === 'num' ? 7.4 : 6.8), from = anchor === 'start' ? +x : anchor === 'end' ? +x - l : +x - l / 2; assert.ok(from >= -1 && from + l <= w + 1 && +y <= h - 2, `${where}: “${s}” does not fit`);
    }
  }
});
