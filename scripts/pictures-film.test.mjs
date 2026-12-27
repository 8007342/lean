// node --test scripts/     The pictures about the film of a flow run backwards: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { backwards, balance, carried, carriedPressure, drift, film, leaf, left } from './pictures/film.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(film, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), near = (a, b, e = 1e-4) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

test('the flow of the film is that of the Lean test, and the leaf follows it both ways', () => {
  assert.ok(source('EulerReverse/Attack.lean').includes('drift x t 0 = Real.sin (2 * Real.pi * (x 1 - t))')); assert.ok(source('PlaneSpin/Attack.lean').includes('layers 0 (EuclideanSpace.single 1 1) 0 1'));
  const e = 1e-4, T = 0.5, back = backwards(drift, T);
  for (const t of [0.1, 0.25, 0.4]) for (const [at, v] of [[leaf, drift], [(s) => leaf(T - s), back]]) { const [a, b] = [at(t + e), at(t - e)], w = v(...at(t), t); near((a[0] - b[0]) / (2 * e), w[0]); near((a[1] - b[1]) / (2 * e), w[1]); }
  assert.notDeepEqual(drift(0, 0, 0).map(Math.abs), drift(0, 0, 0.25).map(Math.abs), 'the flow changes in time');
});
test('the terms balance in both directions, and without the turn they do not', () => {
  const T = 0.375, p = (x, y, t) => carriedPressure(x, y, T - t), unturned = (x, y, t) => carried(x, y, T - t), gap = (v, q, at) => { const b = balance(v, q, at); return b.change + b.carried - b.push; };
  for (const at of [[0.1, 0.2, 0.125], [0.7, 0.4, 0.3]]) { near(gap(carried, carriedPressure, at), 0); near(gap(backwards(carried, T), p, at), 0); assert.ok(Math.abs(gap(unturned, p, at)) > 0.5); }
});
test('with friction the film run backwards rises, and a real flow falls', () => { assert.ok(source('EulerReverse/Test.lean').includes('Real.exp (-(4 * Real.pi ^ 2 * nu * t)) * Real.sin (2 * Real.pi * x 1)')); near(left(0.01, 2), Math.exp(-0.08 * Math.PI ** 2)); assert.equal(left(0, 2), 1); });
test('another claim has another picture, or none', () => {
  no('strips', '-v x (T - t)', '-v x t'); no('same', 'fun x t => -v x (T - t)', 'fun x t => v x (T - t)'); no('stirs', '(Icc 0 T) 0', '(Icc 0 T) nu'); no('turns', '-v x', 'v x'); assert.deepEqual(['strips', 'turns'].map((k) => new Set(drawn.filter((x) => x.p.type === k).map((x) => x.p.show)).size), [2, 2]);
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(film).sort());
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
