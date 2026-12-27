// node --test scripts/     What the pictures of scripts/pictures/ compute, checked in a second way, and what they refuse.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { cardData, longest } from './human-cards.mjs';
import { TYPES, cardPicture } from './human-pictures.mjs';
import { bend, saddleAt, wave } from './pictures/analysis.mjs';
import { grid, largest, parts, steepness } from './pictures/geometry.mjs';
import { ZEROS_TO, zeros, zerosNear, zeta } from './pictures/zeta.mjs';
import { guide, lean } from './site-review.mjs';
import { read } from './site-lib.mjs';

const near = (a, b, e) => assert.ok(Math.abs(a - b) <= e, `${a} and ${b}`), claim = (id) => lean(id).claim;
const caption = (p, l) => cardPicture(p, l).match(/<figcaption>([\s\S]*?)<\/figcaption>/)[1];

test('zeta and its zeros: known values, and none is missing in the strip', () => {
  near(zeta(2, 1e-9)[0], Math.PI ** 2 / 6, 1e-9); near(zeta(0.5, 1e-9)[0], -1.4603545088, 1e-8);
  const z = zeros(); for (const t of z) near(Math.hypot(...zeta(0.5, t)), 0, 1e-7);
  [14.134725142, 21.022039639, 25.010857580].forEach((t, i) => near(z[i], t, 1e-8)); near(zerosNear(111.5, 0.5)[0], 111.02953554, 1e-7); assert.equal(zerosNear(111.5, 0.5).length, 2);
  // The number of all zeros with 0 ≤ Re s ≤ 1 is the number of times that ζ turns around 0 along the edge of a rectangle.
  for (const top of [14, 50, ZEROS_TO + 3]) {
    let turn = 0, last = null; const go = (re, im) => { const v = zeta(re, im); if (last) turn += Math.atan2(v[1] * last[0] - v[0] * last[1], v[0] * last[0] + v[1] * last[1]); last = v; }, along = (n, f) => { for (let i = 0; i <= n; i++) f(i / n); };
    along(400, (s) => go(-0.0 + 2 * s, 1)); along(9000, (s) => go(2, 1 + (top - 1) * s)); along(2000, (s) => go(2 - 2 * s, top)); along(9000, (s) => go(0, top - (top - 1) * s));
    near(turn / (2 * Math.PI), z.filter((t) => t < top).length, 1e-6);
  }
});
test('a triangle is cut without gaps, and the shares say where a point lies', () => {
  const area = (p, q, r) => Math.abs((q.x - p.x) * (r.y - p.y) - (r.x - p.x) * (q.y - p.y)) / 2;
  for (let side = 2; side <= 5; side++) {
    const { points, cells } = grid(side), at = ([r, i]) => points[r][i], corner = [points[side][0], points[side][side], points[0][0]], all = area(...corner), edges = new Map();
    assert.equal(cells.length, side * side); near(cells.reduce((a, c) => a + area(...c.map(at)), 0), all, 1e-6);
    for (const p of points.flat()) p.share.forEach((s, c) => near(s / side, area(p, ...corner.filter((_, i) => i !== c)) / all, 1e-9));
    for (const c of cells) for (const [a, b] of [[0, 1], [0, 2], [1, 2]]) { const k = `${c[a]} ${c[b]}`; edges.set(k, [...(edges.get(k) ?? []), c]); }
    for (const [k, list] of edges) { const [a, b] = k.split(' ').map((s) => at(s.split(',').map(Number))), outer = a.share.some((s, i) => s === 0 && b.share[i] === 0); assert.equal(list.length, outer ? 1 : 2, k); }
  }
});
const SPERNER = claim('mathlib-sperner'), GOOD = ['2', '01', '201', '2111', '01001'];
test('the colours follow the rule, and the number of full triangles is counted', () => {
  const pic = (show, colours = GOOD) => cardPicture({ type: 'triangulation', show, colours }, SPERNER), marked = (s) => s.split('class="hit"').length - 1;
  assert.equal(marked(pic('count')), 3); assert.equal(marked(pic('full')), 3); assert.equal(marked(pic('rule')), 0); assert.match(pic('count'), /there are 3 of them, and 3 is odd/);
  assert.throws(() => pic('rule', ['1', '01', '201', '2111', '01001']), /colour 1 in row 1 breaks/); assert.throws(() => pic('rule', ['2', '01', '201', '2111', '02001']), /colour 2 in row 5 breaks/); assert.throws(() => pic('rule', ['2', '0', '201']), /row r/); assert.throws(() => pic('rule', null), /"side"/);
  const { points } = grid(3); let seed = 7; const next = (n) => { seed = (seed * 48271) % 2147483647; return seed % n; }; // every colouring by the rule gives an odd number, or the drawing stops
  for (let i = 0; i < 200; i++) pic('count', points.map((row) => row.map((p) => { const may = [0, 1, 2].filter((c) => p.share[c]); return may[next(may.length)]; }).join('')));
  assert.match(cardPicture({ type: 'triangulation', show: 'complex', side: 4 }, SPERNER), /15 points, 30 edges and 16 triangles/); // 15 - 30 + 16 = 1, as Euler says
});
test('the box, its shadows, a length and the largest stretch', () => {
  const L = claim('loomis-whitney'), S = [lean('ns-sobolev-six').defs.find((d) => d.name === 'Space').body, claim('ns-sobolev-six')];
  assert.match(caption({ type: 'shadows', sides: [2, 3, 4], show: 'both' }, L), /24² = 576\. The right side is 6 · 12 · 8 = 576/); assert.match(caption({ type: 'shadows', sides: [1, 1, 3], show: 'left' }, L), /volume 3, and its square is 9/); assert.throws(() => cardPicture({ type: 'shadows', sides: [2, 3], show: 'both' }, L), /three whole numbers/);
  assert.match(caption({ type: 'length', coords: [1, 2, 2] }, S[0]), /root of 1 \+ 4 \+ 4 = 9, so it is 3\. The largest coordinate is 2\./); assert.throws(() => cardPicture({ type: 'length', coords: [1, 2] }, S[0]), /three whole/);
  for (const m of [[[2, 1], [0, 1]], [[1, 0], [0, 1]], [[0, 3], [-1, 2]], [[1, 1], [1, 1]], [[0, 0], [0, 2]]]) {
    const size = ([x, y]) => Math.hypot(...m.map(([a, b]) => a * x + b * y)), { norm, v } = largest(m), most = Math.max(...Array.from({ length: 7200 }, (_, i) => size([Math.cos((i * Math.PI) / 3600), Math.sin((i * Math.PI) / 3600)])));
    near(norm, most, 1e-5); near(size(v), norm, 1e-9); near(Math.hypot(...v), 1, 1e-12);
  }
  assert.throws(() => cardPicture({ type: 'stretch', matrix: [[0, 0], [0, 0]] }, S[1]), /not all 0/);
});
test('the box in space: what belongs to it is what the interval of the Lean says', () => {
  const inside = { Ico: (v) => v >= 0 && v < 1, Icc: (v) => v >= 0 && v <= 1, Ioc: (v) => v > 0 && v <= 1, Ioo: (v) => v > 0 && v < 1 }, count = (k, size) => parts(k).filter((p) => p.size === size && p.is).length;
  for (const [k, f] of Object.entries(inside)) {
    const all = parts(k); assert.deepEqual([0, 1, 2].map((n) => all.filter((p) => p.size === n).length), [8, 12, 6]); assert.equal(new Set(all.map((p) => String(p.mid))).size, 26);
    for (const p of all) { assert.equal(p.corners.length, 2 ** p.size); for (const t of [0.2, 0.7]) assert.equal(p.is, p.mid.map((v) => (v === 0.5 ? t : v)).every(f), `${k} ${p.mid}`); assert.deepEqual(p.mid, [0, 1, 2].map((i) => p.corners.reduce((a, c) => a + c[i], 0) / p.corners.length)); }
  }
  assert.deepEqual([0, 1, 2].map((n) => count('Ico', n)), [1, 3, 3]);
  // Boxes [0,1)³ side by side: each point of the grid of halves is in exactly one of the 27 boxes around the middle one.
  for (const p of parts('Ico')) { let n = 0; for (const a of [-1, 0, 1]) for (const b of [-1, 0, 1]) for (const c of [-1, 0, 1]) if ([a, b, c].every((d, i) => inside.Ico(p.mid[i] - d))) n++; assert.equal(n, 1); }
  for (const id of ['ns-space-continuation', 'ns-space-slow']) {
    const L = claim(id), m = cardPicture({ type: 'cube' }, L), of = (x) => m.split(x).length - 1; assert.deepEqual([of('class="pane"'), of('class="line strong"'), of('class="line dash"'), of('class="dot"'), of('class="pt"')], [3, 3, 9, 1, 7], id); assert.match(m, /the lower, the front and the left\. So do the 3 thick edges/);
    const closed = cardPicture({ type: 'cube' }, L.replace('Ico (0 : ℝ) 1', 'Icc (0 : ℝ) 1')); assert.doesNotMatch(closed, /class="line dash"|class="pt"/); assert.throws(() => cardPicture({ type: 'cube' }, L.replace('Ico (0 : ℝ) 1', 'Ico (0 : ℝ) 2')), /is not in this Lean/);
    assert.throws(() => cardPicture({ type: 'cube' }, L.replace('x : Space 3 |', 'x : Space 2 |')), /is not in this Lean/);
  }
});
test('three places for the third power: the integrals, by a formula, and three different values', () => {
  // ∫₀¹ r^(k+2) (1 − r²)^k dr is B((k+3)/2, k+1) / 2; for even k by k steps of integration by parts.
  const exact = (k) => { let v = 1 / (k + 3); for (let j = 1; j <= k; j++) v *= (2 * j) / (k + 3 + 2 * j); return 4 ** k * 4 * Math.PI * v; };
  for (const k of [2, 6]) near(steepness(k) / exact(k), 1, 1e-6);
  const L = claim('ns-sobolev-six'), m = cardPicture({ type: 'brackets', C: 2 }, L), I = exact(2), shown = [...m.matchAll(/text-anchor="start" class="num">(\d+)</g)].map((x) => Number(x[1]));
  assert.deepEqual(shown, [(2 * I) ** 3, 2 * exact(6), 2 * I ** 3].map(Math.round)); assert.equal(m.split('class="in"').length, 4, 'all three look alike'); assert.doesNotMatch(m, /class="hit"/);
  assert.throws(() => cardPicture({ type: 'brackets', C: 1 }, L), /from 2 to 5/); assert.throws(() => cardPicture({ type: 'brackets', C: 2 }, L.replace('^ 2) ^ 3', '^ 2 ^ 3)')), /not in this Lean/);
});
test('the functions in the pictures do what the captions say', () => {
  assert.equal(bend(0), 0); assert.equal(bend(-1), 0); for (const h of [0.02, 0.01]) for (const k of [1, 2, 5]) near(bend(h) / h ** k, 0, 1e-9); // flat at a: every difference quotient goes to 0
  assert.ok(bend(1) > 0.5 && wave(0) === 1);
  assert.deepEqual(saddleAt([1, 1]), [2, -2]); assert.deepEqual(saddleAt([-2, 1]), [2, -2]);
  assert.match(caption({ type: 'curve', show: 'root' }, claim('smooth-extension')), /it is −5 at −0\.01 and −50 at −0\.0001/);
});
test('the order of “there is” and “for every” must be that of the Lean', () => {
  const p = { type: 'oneforall', letter: 'C', over: 'T', examples: ['T = 2', 'T = 3', 'T = 4'] };
  assert.match(cardPicture(p, '∃ C : ℝ, ∀ T : ℝ, 2 ≤ T'), /first C, then every T/); assert.match(cardPicture({ ...p, letter: 'M' }, '∃ M C : ℝ, ∀ x T : ℝ, f'), /first M/);
  for (const l of ['∀ T : ℝ, ∃ C : ℝ, x', '∃ D : ℝ, ∀ T : ℝ, x', '∃ C : ℝ, ∀ x : ℝ, x']) assert.throws(() => cardPicture(p, l), /is not in this Lean/, l);
  assert.throws(() => cardPicture({ ...p, examples: ['a'] }, '∃ C : ℝ, ∀ T : ℝ, x'), /three short texts/);
});
test('real numbers from a closed end, infinity, and the number of zeros below its bound', () => {
  assert.match(cardPicture({ type: 'line', set: 'ℝ', atLeast: 2 }, claim('zeta-zeros-near-height')), /class="dot"[\s\S]*2 itself is allowed/); assert.throws(() => cardPicture({ type: 'line', set: 'ℝ', atLeast: 3 }, claim('zeta-zeros-near-height')), /“a ≤ …”/);
  assert.match(caption({ type: 'line', set: 'ℝ≥0∞' }, claim('loomis-whitney')), /0 and infinity are allowed/); assert.throws(() => cardPicture({ type: 'line', set: 'ℝ', above: 0 }, claim('loomis-whitney')), /kind ℝ|“a < …”/);
  const p = { type: 'points', f: 'zetaZeros', at: [2, 14, 21, 111.5], C: 1 }, L = claim('zeta-zeros-near-height');
  assert.match(caption(p, L), /in the window at T: 0, 1, 1 and 2\./); assert.throws(() => cardPicture({ ...p, C: 0.3 }, L), /too small/); assert.throws(() => cardPicture({ ...p, at: [2, 14, 500] }, L), /from 2 to 115/);
  assert.throws(() => cardPicture({ type: 'zeros', T: 17, show: 'count' }, L), /no zero/); assert.throws(() => cardPicture({ type: 'zeros', T: 300, show: 'zeta' }, L), /from 13/);
});
const cards = guide().theorems.flatMap((t) => (cardData(t.id)?.cards ?? []).map((c) => ({ t, c, text: c.lean.from === 'statement' ? claim(t.id) : lean(t.id).defs.find((d) => d.name === c.lean.from).body })));
test('each picture on a card is about its Lean, and its caption has short sentences', () => {
  let n = 0;
  for (const { t, c, text } of cards) for (const p of [c.picture ?? []].flat()) {
    const where = `${t.id}, card ${c.n ?? c.title}, ${p.type}`, words = caption(p, text).replace(/<[^>]+>/g, ''); n++;
    assert.ok(longest(words).length <= 25, `${where}: ${longest(words).join(' ')}`); assert.doesNotMatch(cardPicture(p, text), /NaN|undefined|Infinity/, where);
    if (p.type !== 'implies' && TYPES[p.type].about) assert.throws(() => cardPicture(p, 'theorem t : 1 = 1'), /not in this Lean/, where);
  }
  assert.ok(n > 60);
});
test('each type is explained in the design, has its fields, and a card takes two pictures at most', () => {
  const design = read('openspec/changes/human-proof-cards/design.md');
  for (const [type, t] of Object.entries(TYPES)) { assert.ok(design.includes(`\n| \`${type}\` |`), `${type} has no row in design.md`); assert.ok(Array.isArray(t.needs) && t.draw.call, type); for (const s of t.shows ?? []) assert.match(design, new RegExp(`\\| \`${type}\` .*\`${s}\``), `${type}: ${s}`); }
  const p = { type: 'implies', if: 'a', then: 'b', not: 'c' }; assert.equal(cardPicture([p, p], '').split('<figure').length, 3); assert.throws(() => cardPicture([p, p, p], ''), /3 pictures, and 2 is the most/);
  assert.throws(() => cardPicture({ type: 'curve', show: 'xy' }, ''), /"show" is xy, not one of before/);
});
