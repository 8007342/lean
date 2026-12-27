// node --test scripts/     The pictures about a flow that comes to rest: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { factor, rateOf, resting, speed, stirring } from './pictures/rest.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(resting, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: code.claim }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type, show) => drawn.find((x) => x.p.type === type && x.p.show === show), near = (a, b, e = 1e-9) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`);

test('the layers are those of the Lean test, and both kinds of stripes solve the equations with pressure 0', () => {
  const src = readFileSync(join(ROOT, 'lean/LeanBoard/Decay/RestTest.lean'), 'utf8');
  assert.match(src, /c \+ \(fade nu t \* Real\.sin \(2 \* Real\.pi \* \(x j - c j \* t\)\)\) • EuclideanSpace\.single i 1/); assert.match(src, /fade \(nu t : ℝ\) : ℝ := Real\.exp \(-\(4 \* Real\.pi \^ 2 \* nu \* t\)\)/);
  // Layers that slide along the wind: the flow does not carry them, so the equation is ∂v/∂t = ν v″.
  const e = 1e-4; for (const k of [1, 2]) for (const nu of [0, 0.01, 0.1]) for (const y of [0.1, 0.37]) { const t = 0.4, f = (s, z) => speed(nu, s, k)(z); near((f(t + e, y) - f(t - e, y)) / (2 * e), (nu * (f(t, y + e) - 2 * f(t, y) + f(t, y - e))) / e ** 2, 1e-4); }
});
test('the total is that of the Lean test: the wide stripes are on the bound at every time, and the finer ones are below it', () => {
  const K = rateOf('fades', of('fades').text); assert.equal(K, 8);
  for (const nu of [0, 0.005, 0.01, 0.3]) for (const t of [0, 0.3, 1, 2]) {
    near(stirring(nu, t), Math.exp(-8 * Math.PI ** 2 * nu * t) / 2); near(stirring(nu, t), factor(K, nu, t) * stirring(nu, 0)); near(stirring(nu, t, 2), Math.exp(-32 * Math.PI ** 2 * nu * t) / 2);
    if (nu * t) assert.ok(stirring(nu, t, 2) < factor(K, nu, t) * stirring(nu, 0, 2)); else near(stirring(nu, t, 2), 0.5);
  }
});
test('a Lean text with another factor, another mean or another box gets no picture', () => {
  const { text } = of('stripes'), no = (p, from, to, why = /not in this Lean/) => { assert.ok(text.includes(from), from); assert.throws(() => cardPicture(p, text.replaceAll(from, to)), why, `${p.type}: ${to}`); };
  no({ type: 'stripes' }, '-(8 *', '-(9 *', /lies above the bound/); no({ type: 'stripes' }, '-(8 *', '-(7 *', /do not reach the bound/); no({ type: 'stripes' }, '≤\n', '=\n');
  for (const type of ['stripes', 'fades']) no({ type }, 'nu * t', 'nu');
  for (const show of ['start', 'later']) { no({ type: 'wind', show }, 'u₀ y', 'v y t'); no({ type: 'wind', show }, '‖ ^ 2', '‖'); }
  no({ type: 'boxes' }, 'Ico (0 : ℝ) 1', 'Icc (0 : ℝ) 1');
  assert.match(cardPicture({ type: 'fades' }, text.replace('-(8 *', '-(4 *')), /0, 0\.005 and 0\.02\. All three begin at 1\. At the time 1 they are at 1\.000, 0\.821 and 0\.454/);
});
test('the box has the sides where a coordinate is 0, in one, two and three directions', () => {
  assert.match(of('boxes').svg, /Of the 4 sides of the square, 2 belong to it\. Of the 12 edges of the cube, 3 do\./);
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(resting).sort());
  for (const { id, n, p, svg } of drawn) {
    const where = `${id}, card ${n}, ${p.type}`, [, w, h] = svg.match(/viewBox="0 0 (\S+) (\S+)"/).map(Number); assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /not in this Lean/, where); assert.doesNotMatch(svg, /NaN|undefined|Infinity/, where);
    for (const s of svg.match(/<figcaption>([\s\S]*)<\/figcaption>/)[1].split(/(?<=[.?!])\s+/)) assert.ok(s.split(/\s+/).length <= 25, `${where}: ${s}`);
    for (const [, d] of svg.matchAll(/ d="([^"]+)"/g)) for (const [, x, y] of d.matchAll(/[ML](-?[\d.]+) (-?[\d.]+)/g)) assert.ok(+x >= 0 && +x <= w && +y >= 0 && +y <= h, `${where}: a line at ${x}, ${y}`);
    for (const [, x, y, anchor, cls, s] of svg.matchAll(/<text x="([^"]+)" y="([^"]+)" text-anchor="(\w+)"(?: class="(\w+)")?>([^<]*)</g)) {
      const l = s.length * (cls === 'num' ? 7.4 : 6.8), from = anchor === 'start' ? +x : anchor === 'end' ? +x - l : +x - l / 2; assert.ok(from >= -1 && from + l <= w + 1 && +y <= h - 2, `${where}: “${s}” does not fit`);
    }
  }
});
