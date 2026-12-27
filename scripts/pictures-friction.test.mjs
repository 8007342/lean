// node --test scripts/     The pictures about friction and the direction of time: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { T, backwards } from './pictures/film.mjs';
import { WIND, blown, drifting, factor, friction, layers, stirring } from './pictures/friction.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(friction, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), near = (a, b, e = 1e-4) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

test('the layers are those of the Lean test, friction slows them, and the leaves follow the arrows both ways', () => {
  assert.ok(source('EulerReverse/Test.lean').includes('!₂[Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.sin (2 * Real.pi * x 1), 0]')); const e = 1e-4, nu = 0.04, v = layers(nu);
  near((v(0, 0.3, 0.2 + e)[0] - v(0, 0.3, 0.2 - e)[0]) / (2 * e), (nu * (v(0, 0.3 + 1e-3, 0.2)[0] + v(0, 0.3 - 1e-3, 0.2)[0] - 2 * v(0, 0.3, 0.2)[0])) / 1e-6, 1e-3);
  for (const [at, f] of [[drifting(nu), v], [blown, () => WIND]]) for (const t of [0.1, 0.3]) for (const [p, w] of [[at, f], [(s) => at(T - s), backwards(f, T)]]) { const [a, b] = [p(t + e), p(t - e)], q = w(...p(t), t); near((a[0] - b[0]) / (2 * e), q[0]); near((a[1] - b[1]) / (2 * e), q[1]); }
});
test('the stirring of the layers shrinks by the factor of comes_to_rest', () => {
  assert.ok(readFileSync(join(ROOT, 'lean/LeanBoard/Statements/ComesToRest.lean'), 'utf8').includes('Real.exp (-(8 * Real.pi ^ 2 * nu * t))'));
  for (const t of [0, 0.5, 2]) { near(stirring(0.01, t), factor(0.01, t) * stirring(0.01, 0)); let s = 0; for (let i = 0; i < 40; i++) s += layers(0.01)(0, (i + 0.5) / 40, t)[0] ** 2 / 40; near(s, stirring(0.01, t)); }
  assert.ok(factor(0.01, 1) < 1); assert.equal(factor(0, 1), 1, 'without friction nothing is squeezed');
});
test('another claim has another picture, or none', () => { no('fading', '-v x (T - t)', 'v x (T - t)'); no('steady', '∃ c, ∀ t ∈ Icc 0 T', '∀ t ∈ Icc 0 T, ∃ c'); no('bars', '0 < nu', '0 ≤ nu'); no('squeeze', '0 < nu', '0 ≤ nu'); });
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(friction).sort());
  for (const { id, n, p, svg } of drawn) {
    const where = `${id}, card ${n}, ${p.type}`, [, w, h] = svg.match(/viewBox="0 0 (\S+) (\S+)"/).map(Number); assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /not in this Lean/, where); assert.doesNotMatch(svg, /NaN|undefined|Infinity/, where);
    for (const s of svg.match(/<figcaption>([\s\S]*)<\/figcaption>/)[1].split(/(?<=[.?!])\s+/)) assert.ok(s.split(/\s+/).length <= 25, `${where}: ${s}`);
    for (const [, d] of svg.matchAll(/ d="([^"]+)"/g)) for (const [, x, y] of d.matchAll(/[ML](-?[\d.]+) (-?[\d.]+)/g)) assert.ok(+x >= 0 && +x <= w && +y >= 0 && +y <= h, `${where}: a line at ${x}, ${y}`);
    for (const [, x, y, a, b] of svg.matchAll(/<rect class="[^"]*" x="([^"]+)" y="([^"]+)" width="([^"]+)" height="([^"]+)"/g)) assert.ok(+x >= 0 && +x + +a <= w && +y >= 0 && +y + +b <= h, `${where}: a box at ${x}, ${y}`);
    for (const [, x, y, anchor, cls, s] of svg.matchAll(/<text x="([^"]+)" y="([^"]+)" text-anchor="(\w+)"(?: class="(\w+)")?>([^<]*)</g)) {
      const l = s.length * (cls === 'num' ? 7.4 : 6.8), from = anchor === 'start' ? +x : anchor === 'end' ? +x - l : +x - l / 2; assert.ok(from >= -1 && from + l <= w + 1 && +y <= h - 2, `${where}: “${s}” does not fit`);
    }
  }
});
