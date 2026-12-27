// node --test scripts/     The pictures about flows that are the same at every height: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { HEIGHTS, PLACES, drift, layered, step } from './pictures/heights.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(layered, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: code.claim }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type, show) => drawn.find((x) => x.p.type === type && x.p.show === show), near = (a, b, e = 1e-6) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`);

test('the flow in the picture is the one of the Lean test, and it solves the equations with pressure 0', () => {
  assert.match(readFileSync(join(ROOT, 'lean/LeanBoard/HeightIndep/Test.lean'), 'utf8'), /!₂\[fade nu t \* Real\.sin \(2 \* Real\.pi \* \(x 1 - t\)\), 1, fade nu t \* Real\.cos \(2 \* Real\.pi \* \(x 1 - t\)\)\]/);
  const e = 1e-4, x = [0.3, 0.17, 0.8], t = 0.25;
  for (const nu of [0, 0.01, 0.3]) {
    const f = (y, s = t) => drift(nu, s)(y), move = (k, d) => x.map((v, i) => (i === k ? v + d : v)), v = f(x); let div = 0;
    for (const i of [0, 1, 2]) {
      const dt = (f(x, t + e)[i] - f(x, t - e)[i]) / (2 * e), d = [0, 1, 2].map((k) => (f(move(k, e))[i] - f(move(k, -e))[i]) / (2 * e)), lap = [0, 1, 2].reduce((a, k) => a + (f(move(k, e))[i] - 2 * v[i] + f(move(k, -e))[i]) / e ** 2, 0);
      near(dt + d.reduce((a, q, k) => a + v[k] * q, 0), nu * lap, 1e-4); div += d[i];
    }
    near(div, 0);
  }
});
test('the flow is the same at the three heights, it rises and falls, and it has changed at the later time', () => {
  for (const t of [0, 0.25]) for (const x of PLACES) for (const h of HEIGHTS) assert.deepEqual(drift(0.01, t)([x[0], x[1], h]), drift(0.01, t)(x));
  const third = PLACES.map((x) => drift(0.01, 0)(x)[2]); assert.ok(Math.max(...third) > 0.9 && Math.min(...third) < -0.9);
  // An arrow points up exactly where the water rises, and level where the third component is 0.
  for (const [show, t] of [['start', 0], ['later', 0.25]]) {
    const up = [...of('heights', show).svg.matchAll(/class="line thick" d="M\S+ (\S+) L\S+ (\S+)"/g)].map((m) => m[1] - m[2]); assert.equal(up.length, PLACES.length * HEIGHTS.length);
    up.forEach((d, i) => near(d, 23 * drift(0.01, t)(PLACES[i % PLACES.length])[2], 0.11));
  }
  assert.ok(PLACES.some((x) => Math.abs(drift(0.01, 0.25)(x)[2] - drift(0.01, 0)(x)[2]) > 0.5));
});
test('the direction and the length of the step are read from the Lean, and another direction is refused', () => {
  const claim = of('lift').text, other = claim.replaceAll('single 2 1', 'single 1 1');
  assert.deepEqual(step('t', claim)([1, 2, 3], -0.5), [1, 2, 2.5]); assert.deepEqual(step('t', other)([1, 2, 3], -0.5), [1, 1.5, 3]);
  assert.notEqual(cardPicture({ type: 'lift' }, claim), cardPicture({ type: 'lift' }, other));
  for (const show of ['start', 'later']) assert.throws(() => cardPicture({ type: 'heights', show }, other), /not the same after the step/);
  assert.throws(() => cardPicture({ type: 'lift' }, claim.replace('single 2 1', 'single 1 1')), /one step/);
  assert.throws(() => cardPicture({ type: 'lift' }, claim.replaceAll('(h : ℝ)', '(h : ℕ)')), /not in this Lean/);
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(layered).sort());
  for (const { id, n, p, svg } of drawn) {
    const where = `${id}, card ${n}, ${p.type}`, [, w, h] = svg.match(/viewBox="0 0 (\S+) (\S+)"/).map(Number); assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /not in this Lean/, where); assert.doesNotMatch(svg, /NaN|undefined|Infinity/, where);
    for (const s of svg.match(/<figcaption>([\s\S]*)<\/figcaption>/)[1].split(/(?<=[.?!])\s+/)) assert.ok(s.split(/\s+/).length <= 25, `${where}: ${s}`);
    for (const [, d] of svg.matchAll(/ d="([^"]+)"/g)) for (const [, x, y] of d.matchAll(/[ML](-?[\d.]+) (-?[\d.]+)/g)) assert.ok(+x >= 0 && +x <= w && +y >= 0 && +y <= h, `${where}: a line at ${x}, ${y}`);
    for (const [, x, y, anchor, cls, s] of svg.matchAll(/<text x="([^"]+)" y="([^"]+)" text-anchor="(\w+)"(?: class="(\w+)")?>([^<]*)</g)) {
      const l = s.length * (cls === 'num' ? 7.4 : 6.8), from = anchor === 'start' ? +x : anchor === 'end' ? +x - l : +x - l / 2; assert.ok(from >= -1 && from + l <= w + 1 && +y <= h - 2, `${where}: “${s}” does not fit`);
    }
  }
});
