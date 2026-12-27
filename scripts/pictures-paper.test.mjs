// node --test scripts/     The pictures about regular polygons on graph paper: what they compute, what they refuse, that they fit.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { COUNTS, RECTANGLE, RHOMBUS, SIDE, SPACE, TILTED, TO_FRO, corners, polygons, same, sides2, square2, top } from './pictures/paper.mjs';
import { ROOT } from './site-lib.mjs';
import { guide, lean } from './site-review.mjs';

const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => [c.picture].flat().filter((p) => p && Object.hasOwn(polygons, p.type)).map((p) => ({ id: t.id, n: i + 1, p, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }))); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const of = (type) => drawn.findLast((x) => x.p.type === type), near = (a, b, e = 1e-4) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`), source = (f) => readFileSync(join(ROOT, 'lean/LeanBoard', f), 'utf8').replace(/\s+/g, ' ');
const no = (type, from, to) => { const x = of(type); assert.ok(x.text.includes(from), from); assert.throws(() => cardPicture(x.p, x.text.replaceAll(from, to)), /not in this Lean/, `${type}: ${to}`); };

/** The definition in lean/LeanBoard/Defs/RegularPolygon.lean, word for word. On a circle: the distances from the point that the first three corners fix. */
const regular = (P) => { if (P.length < 3 || P.some((p, i) => P.some((q, j) => i < j && square2(p, q) < 1e-12))) return false; const [[a, b], [c, d], [e, f]] = P, g = 2 * ((c - a) * (f - b) - (d - b) * (e - a)); if (Math.abs(g) < 1e-12) return false;
  const u = (c - a) ** 2 + (d - b) ** 2, w = (e - a) ** 2 + (f - b) ** 2, m = [a + ((f - b) * u - (d - b) * w) / g, b + ((c - a) * w - (e - a) * u) / g]; return same(P.map((p) => square2(p, m))) && same(sides2(P)); };
test('the figures are those of the Lean tests, and each is refused by one condition only', () => {
  const s = source('Scherrer/Attack.lean'), t = source('Scherrer/Test.lean'); for (const part of ['![!₂[0, 0], !₂[3, 1], !₂[2, 4], !₂[-1, 3]]', '![!₂[2, 0], !₂[0, 1], !₂[-2, 0], !₂[0, -1]]', '![!₂[0, 0], !₂[2, 0], !₂[2, 1], !₂[0, 1]]', '![!₂[1, 0], !₂[-1, 0], !₂[1, 0], !₂[-1, 0], !₂[1, 0], !₂[-1, 0]]', 'Real.cos (2 * (2 * Real.pi * k / 5))']) assert.ok(s.includes(part), part); assert.ok(t.includes('![(1, 0, 0), (0, 1, 0), (0, 0, 1)]'));
  assert.ok(regular(TILTED)); for (const P of [RHOMBUS, RECTANGLE, TO_FRO]) assert.ok(!regular(P)); assert.ok(same(sides2(RHOMBUS))); assert.ok(same(RECTANGLE.map((p) => square2(p, [1, 0.5])))); assert.ok(same(sides2(TO_FRO)) && same(TO_FRO.map((p) => square2(p, [0, 0]))));
  assert.deepEqual(sides2(TILTED), [10, 10, 10, 10]); assert.deepEqual(SPACE.map((p, k) => square2(p, SPACE[(k + 1) % 3])), [2, 2, 2]);
});
test('the polygons and the star meet the definition', () => { for (const n of COUNTS) assert.ok(regular(corners(n))); const star = corners(5, 2); assert.ok(regular(star)); near(Math.sqrt(sides2(star)[0]), 2 * Math.sin((2 * Math.PI) / 5)); near(Math.sqrt(sides2(corners(5))[0]), 2 * Math.sin(Math.PI / 5)); });
test('the triangle has equal sides and misses the crossings; no other regular polygon but a square is on a small piece of paper', () => {
  const T = top(SIDE); assert.ok(regular([[0, 0], [SIDE, 0], T])); near(T[1] ** 2, 12); assert.ok(of('almost').svg.includes('3.46…')); assert.ok(of('almost').svg.includes('root of 12'));
  // From each side that starts at (0, 0) go on with the turn of the polygon, and see whether all corners are whole.
  const whole = (v) => Math.abs(v - Math.round(v)) < 1e-9, fits = new Set(); for (let n = 3; n <= 12; n++) for (let a = -12; a <= 12; a++) for (let b = -12; b <= 12; b++) { if (!a && !b) continue; const w = (2 * Math.PI) / n; let [x, y, u, v] = [0, 0, a, b], ok = true; for (let k = 0; k < n && ok; k++) { x += u; y += v; [u, v] = [u * Math.cos(w) - v * Math.sin(w), u * Math.sin(w) + v * Math.cos(w)]; ok = whole(x) && whole(y); } if (ok) fits.add(n); } assert.deepEqual([...fits], [4]);
});
test('another claim has another picture, or none', () => {
  no('tofro', 'v j = v k → j = k', 'j = k → v j = v k'); no('oncircle', '∃ r : ℝ, ∀ k', '∀ k, ∃ r : ℝ'); no('unequal', '∃ s : ℝ, ∀ k', '∀ k, ∃ s : ℝ'); no('closing', 'v (k + 1)', 'v (k + 2)'); no('fivestar', '(k + 1)', '(k + 2)'); no('manysides', 'IsRegularPolygon v', 'IsPolygon v'); no('almost', 'q : ℚ', 'q : ℝ'); no('tilted', 'n = 4', 'n = 6'); no('spacetriangle', '(Fin 2)', '(Fin 3)');
});
test('each picture is only for its own Lean, every type is on a card, and nothing leaves the drawing', () => {
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(polygons).sort());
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
