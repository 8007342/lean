// Pictures with points and shapes: triangulations, a box with its shadows, the length of a vector, how much a linear map stretches.
import { and, cell, dec, dot, lineTo, near, refuse, ring, text, upTo } from './base.mjs';

/** A triangle cut into side² small ones. `points[row][i]`: place, and the shares of the corners 0 (left), 1 (right), 2 (top). A share is 0
 *  exactly if the point lies in the hull of the other two corners. `cells` are triples of [row, i]. */
export function grid(side, W = 264, H = 196) {
  const points = upTo(side + 1).map((r) => upTo(r + 1).map((i) => ({ x: 160 + ((i - r / 2) * W) / side, y: 16 + (r * H) / side, share: [r - i, i, side - r] }))), cells = [];
  for (let r = 0; r < side; r++) for (let i = 0; i <= r; i++) { cells.push([[r, i], [r + 1, i], [r + 1, i + 1]]); if (i < r) cells.push([[r, i], [r, i + 1], [r + 1, i + 1]]); }
  return { points, cells };
}
const TRIANGLES = { corners: 'AffineIndependent ℝ v', complex: 'Geometry.SimplicialComplex', fill: 'K.space = convexHull ℝ (Set.range v)', colours: 'c : E → Fin (n + 1)', rule: "∀ x ∈ K.vertices, x ∉ convexHull ℝ (v '' {c x}ᶜ)", full: 'Set.SurjOn c s Set.univ', count: 'Odd {s ∈ K.faces | Set.SurjOn c s Set.univ}.ncard' };
function triangulation({ show, side, colours }) {
  const no = refuse('triangulation');
  if (show === 'corners') {
    const tri = [[20, 110], [140, 110], [70, 20]], flat = [[190, 110], [240, 72.5], [300, 27.5]], name = (p, i, dx = 0, dy = 22) => dot(...p) + text(p[0] + dx, p[1] + dy, `v${'₀₁₂'[i]}`, 'num');
    return [320, 160, 'On the left three corners of a triangle. On the right three points on one line.', lineTo(tri, 'in', 'Z') + tri.map((p, i) => name(p, i, i === 2 ? 18 : 0, i === 2 ? 4 : 22)).join('') + lineTo(flat, 'line dash') + flat.map((p, i) => name(p, i)).join('') + text(80, 154, 'allowed', 'num') + text(245, 154, 'not allowed', 'num'),
      'The case n = 2, with three corners. On the left they are not on one line, and they span a triangle. On the right they are on one line, and the condition excludes that.'];
  }
  if (colours) side = colours.length - 1;
  if (!(Number.isInteger(side) && side >= 2 && side <= 5)) no('it needs "side" from 2 to 5, or "colours", one text for each row from the top');
  const { points, cells } = grid(side), all = points.flat(), at = ([r, i]) => points[r][i], shape = (c, cls) => lineTo(c.map((k) => [at(k).x, at(k).y]), cls, 'Z'), big = lineTo([[160, 16], [28, 212], [292, 212]], 'line strong', 'Z');
  if (show === 'fill') return [320, 226, `${cells.length} small triangles fill the big one.`, cells.map((c) => shape(c, 'in')).join('') + big, `The thick line is the big triangle. ${cells.length} small triangles fill it, with no gap, and nothing sticks out. This is one example with n = 2.`];
  if (show === 'complex') {
    const edges = new Set(cells.flatMap((c) => [[0, 1], [0, 2], [1, 2]].map(([a, b]) => `${c[a]}-${c[b]}`))).size;
    return [320, 318, `A complex with ${all.length} points, ${edges} edges and ${cells.length} triangles, and below it two pieces that do not fit.`, cells.map((c) => shape(c, 'in')).join('') + all.map((p) => dot(p.x, p.y, 4)).join('')
      + lineTo([[60, 270], [160, 270], [110, 230]], 'hit', 'Z') + lineTo([[110, 270], [160, 270], [135, 306]], 'hit', 'Z') + dot(110, 270, 4) + text(176, 262, 'not allowed:', 'num', 'start') + text(176, 280, 'a corner in the', '', 'start') + text(176, 298, 'middle of an edge', '', 'start'),
      `Above, an example with n = 2: it has ${all.length} points, ${edges} edges and ${cells.length} triangles. Two of the triangles share an edge, share a corner, or do not meet.`];
  }
  if (!colours) no(`“${show}” needs "colours"`);
  if (colours.some((s, r) => !new RegExp(`^[012]{${r + 1}}$`).test(s))) no('row r of "colours" must have r digits, each 0, 1 or 2');
  points.forEach((row, r) => row.forEach((p, i) => { p.c = Number(colours[r][i]); if (!p.share[p.c]) no(`the colour ${p.c} in row ${r + 1} breaks the rule`); }));
  const full = cells.filter((c) => new Set(c.map((k) => at(k).c)).size === 3), n = full.length;
  if (n % 2 === 0) no(`${n} full triangles, against the lemma`);
  const mark = show === 'full' || show === 'count', mid = (c, k) => c.reduce((a, x) => a + at(x)[k], 0) / 3;
  const body = cells.map((c) => shape(c, mark && full.includes(c) ? 'hit' : 'off')).join('') + big + all.map((p) => `<circle class="pt" cx="${p.x.toFixed(1)}" cy="${p.y.toFixed(1)}" r="11"/>${text(p.x.toFixed(1), (p.y + 5).toFixed(1), p.c, 'num')}`).join('');
  if (show === 'colours') return [320, 228, `Each of the ${all.length} points has the colour 0, 1 or 2.`, body, `The case n = 2, with the three colours 0, 1 and 2. The number in a circle is the colour of that point. Every one of the ${all.length} points has one colour.`];
  if (show === 'rule') return [320, 252, `The corners have the colours 0, 1 and 2. A point on a side has the number of one of its two ends.`, body + text(52, 104, '0 or 2', 'num') + text(268, 104, '1 or 2', 'num') + text(160, 244, '0 or 1', 'num'), 'Beside each side stand the colours that are allowed on it. Each corner has only its own number. The points inside may have any of the three.'];
  if (show === 'full') return [320, 228, `${n} small triangles have all three colours.`, body, `The marked triangles have the colours 0, 1 and 2 on their corners. In every other triangle a colour is missing. A single point or edge never has all three.`];
  return [320, 228, `${n} small triangles have all three colours, an odd number.`, body + full.map((c, i) => text(mid(c, 'x').toFixed(1), (mid(c, 'y') + 5).toFixed(1), 'abcdefghi'[i], 'big')).join(''), `The marked triangles have all three colours. In this example there are ${n} of them, and ${n} is odd. One example is not the proof.`];
}

// A box with sides a (to the right), b (into the depth) and c (up); (x, y) is its front corner below on the left.
function box([a, b, c], x, y, s, cls) {
  const p = (i, j, k) => [x + (i * a + j * b * 0.55) * s, y - (k * c + j * b * 0.4) * s], face = (...q) => lineTo(q, cls, 'Z');
  return { p, body: face(p(0, 0, 0), p(1, 0, 0), p(1, 0, 1), p(0, 0, 1)) + face(p(1, 0, 0), p(1, 1, 0), p(1, 1, 1), p(1, 0, 1)) + face(p(0, 0, 1), p(1, 0, 1), p(1, 1, 1), p(0, 1, 1)) + lineTo([p(0, 0, 0), p(0, 1, 0), p(1, 1, 0)], 'line dash') + lineTo([p(0, 1, 0), p(0, 1, 1)], 'line dash') };
}
function shadows({ sides, show }) {
  const no = refuse('shadows');
  if (!Array.isArray(sides) || sides.length !== 3 || sides.some((v) => !(Number.isInteger(v) && v >= 1 && v <= 4))) no('"sides" must be three whole numbers from 1 to 4');
  const [a, b, c] = sides, v = a * b * c, areas = [a * b, b * c, a * c], product = areas.reduce((x, y) => x * y, 1), left = show === 'left' || show === 'both', right = show === 'right' || show === 'both', s = 19;
  if (v * v > product) no('the volume squared is more than the product, against the theorem');
  const w = (a + b * 0.55) * s, top = 14 + (c + b * 0.4) * s, B = box(sides, 90 - w / 2, top, s, left ? 'hit' : 'in');
  const rects = [['f', 'x', 'y', a, b], ['g', 'y', 'z', b, c], ['h', 'x', 'z', a, c]], y0 = top + 42, high = Math.max(b, c) * s, end = y0 + high;
  const body = B.body + text(200, 40, `x: ${a}`, 'num', 'start') + text(200, 60, `y: ${b}`, 'num', 'start') + text(200, 80, `z: ${c}`, 'num', 'start') + (left ? text(200, 104, `volume ${v}`, 'num', 'start') : '')
    + rects.map(([f, p, q, m, n], i) => { const cx = 55 + i * 105; return `<rect class="${right ? 'hit' : 'in'}" x="${cx - (m * s) / 2}" y="${end - n * s}" width="${m * s}" height="${n * s}"/>${text(cx, end + 20, `${f}(${p}, ${q})`, 'num')}${text(cx, end + 38, `${m} × ${n} = ${m * n}`)}`; }).join('') + text(6, y0 - 12, 'its three shadows', '', 'start');
  const from = `The box has sides ${a}, ${b} and ${c}.`, one = 'Let f, g and h be 1 on its shadows and 0 elsewhere.';
  const sum = left && right ? ` ${v}² = ${v * v}, and ${areas.join(' · ')} = ${product}.` : left ? ` The volume is ${v}, and its square is ${v * v}.` : right ? ` The product of the areas is ${areas.join(' · ')} = ${product}.` : '';
  const words = { pairs: `${from} Each shadow forgets one direction: f forgets z, g forgets x, and h forgets y. So each letter belongs to two of the three shadows.`,
    left: `${from} ${one} Then the product under the integral is 1 on the box and 0 elsewhere. So the integral is the volume ${v}, and its square is ${v * v}.`,
    right: `${from} ${one} Then each square is also 1 or 0, so each integral is the area of a shadow. The product is ${areas.join(' · ')} = ${product}.`,
    both: `${from} ${one} The left side is ${v}² = ${v * v}. The right side is ${areas.join(' · ')} = ${product}. For a box the two are equal; other bodies can give less on the left.` }[show];
  return [320, end + 48, `${from} Its shadows have the areas ${and(areas)}.${sum}`, body, words];
}

function length({ coords }) {
  if (!Array.isArray(coords) || coords.length !== 3 || coords.some((v) => !(Number.isInteger(v) && v >= 1 && v <= 4))) refuse('length')('"coords" must be three whole numbers from 1 to 4');
  const [a, b, c] = coords, s = 120 / Math.max(a + b * 0.55, c + b * 0.4), top = 14 + (c + b * 0.4) * s, B = box(coords, 30, top, s, 'off'), sq = coords.map((v) => v * v), n = sq.reduce((x, y) => x + y), end = B.p(1, 1, 1);
  return [320, top + 30, `The vector (${coords.join(', ')}) has the length ${near(Math.sqrt(n))}.`, B.body + lineTo([B.p(0, 0, 0), end], 'line strong') + dot(...B.p(0, 0, 0)) + dot(...end) + text(B.p(0, 0, 0)[0], top + 22, '(0, 0, 0)') + text(end[0] + 10, end[1] + 5, `(${coords.join(', ')})`, 'num', 'start') + text(196, top - 24, `length ${near(Math.sqrt(n))}`, 'num', 'start'),
    `The thick line goes from (0, 0, 0) to (${coords.join(', ')}). Its length is the root of ${sq.join(' + ')} = ${n}, so it is ${near(Math.sqrt(n))}. The largest coordinate is ${Math.max(...coords)}.`];
}

/** The largest stretch of a 2×2 matrix, and the vector of length 1 for which it occurs. */
export function largest([[a, b], [c, d]]) {
  const p = a * a + c * c, q = a * b + c * d, r = b * b + d * d, m = (p + r) / 2 + Math.hypot((p - r) / 2, q), v = Math.abs(q) > 1e-12 ? [q, m - p] : p >= r ? [1, 0] : [0, 1], n = Math.hypot(...v);
  return { norm: Math.sqrt(m), v: v.map((x) => x / n) };
}
function stretch({ matrix }) {
  if (!Array.isArray(matrix) || matrix.length !== 2 || matrix.some((r) => !Array.isArray(r) || r.length !== 2 || r.some((x) => typeof x !== 'number' || Math.abs(x) > 5)) || !matrix.flat().some(Boolean)) refuse('stretch')('"matrix" must be two rows of two numbers, not all 0');
  const { norm, v } = largest(matrix), map = ([x, y]) => matrix.map(([a, b]) => a * x + b * y), s = 66 / Math.max(norm, 1), round = upTo(72).map((i) => [Math.cos((i * Math.PI) / 36), Math.sin((i * Math.PI) / 36)]), at = (cx) => ([x, y]) => [cx + x * s, 78 - y * s], L = at(80), R = at(240), w = map(v);
  const axes = [80, 240].map((cx) => `<path class="off" d="M${cx - 72} 78 H${cx + 72} M${cx} 6 V150"/>`).join('');
  return [320, 176, `The circle of vectors of length 1, and its image. The longest image has the length ${near(norm)}.`, axes + lineTo(round.map(L), 'in', 'Z') + lineTo(round.map(map).map(R), 'in', 'Z') + lineTo([[80, 78], L(v)], 'line strong') + lineTo([[240, 78], R(w)], 'line strong') + dot(...L(v)) + dot(...R(w)) + text(80, 170, 'length 1', 'num') + text(240, 170, `largest: ${near(norm)}`, 'num'),
    `An example in the plane: a linear map with the rows (${matrix.map((r) => r.join(', ').replaceAll('-', '−')).join(') and (')}). On the left are all vectors of length 1. On the right is where they go. The longest one there has length ${near(norm)}, and that is the norm.`];
}

/** The faces, edges and corners of the box [0,1]³, each as its corners, and if it belongs to the set {x | ∀ i, x i ∈ I}, where I is the interval of the Lean. */
export function parts(kind) {
  const has = (v) => (v > 0 || kind[1] === 'c') && (v < 1 || kind[2] === 'c'), all = upTo(27).map((n) => [n % 3, Math.floor(n / 3) % 3, Math.floor(n / 9)].map((v) => [0, 1, 0.5][v]));
  return all.map((mid) => ({ size: mid.filter((v) => v === 0.5).length, mid, corners: upTo(8).map((n) => [n & 1, (n >> 1) & 1, n >> 2]).filter((c) => c.every((v, i) => mid[i] === 0.5 || mid[i] === v)), is: mid.every(has) })).filter((p) => p.size < 3);
}
function cube(_, lean) {
  const no = refuse('cube'), kind = lean.replace(/\s+/g, ' ').match(/\{x : Space 3 \| ∀ i, x i ∈ (?:Set\.)?(I[co][co]) \(0 : ℝ\) 1\}/)?.[1];
  if (!kind) no('“{x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}” is not in this Lean');
  const s = 104, P = ([x, y, z]) => [44 + (x + y * 0.52) * s, 156 - (z + y * 0.36) * s], all = parts(kind), next = ([x, y, z]) => P([x + 1, y, z]), of = (n) => all.filter((p) => p.size === n), round = ([a, b, c, d]) => [a, b, d, c].map(P);
  const edge = (p, at, cls) => lineTo(p.corners.map(at), cls), beside = of(1).filter((p) => p.corners.some((c) => c[0] === 1));
  const body = beside.map((p) => edge(p, next, 'off')).join('') + of(2).filter((p) => p.is).map((p) => lineTo(round(p.corners), 'pane', 'Z')).join('') + of(1).map((p) => edge(p, P, p.is ? 'line strong' : 'line dash')).join('') + of(0).map((p) => (p.is ? dot : ring)(...P(p.mid))).join('')
    + text(P([0, 0, 0])[0], 178, '0') + text(P([1, 0, 0])[0], 178, '1') + text(P([0.5, 0, 0])[0], 178, 'x₁', 'num') + text(P([0, 0.5, 0])[0] + 16, P([0, 0.5, 0])[1] + 9, 'x₂', 'num') + text(26, P([0, 0, 1])[1] + 5, '1') + text(26, P([0, 0, 0])[1] + 5, '0') + text(26, P([0, 0, 0.5])[1] + 5, 'x₃', 'num') + text(...P([1.62, 0, 0]).map((v, i) => v + (i ? 22 : 0)), 'the next box');
  const name = { '0.5,0.5,0': 'the lower', '0.5,0.5,1': 'the upper', '0,0.5,0.5': 'the left', '1,0.5,0.5': 'the right', '0.5,0,0.5': 'the front', '0.5,1,0.5': 'the back' }, faces = (is) => of(2).filter((p) => p.is === is).map((p) => name[p.mid]), [yes, out] = [true, false].map(faces), n = (k) => of(k).filter((p) => p.is).length;
  const words = `${yes.length ? `The tinted faces belong to the box: ${and(yes)}.` : 'No face belongs to the box.'} ${n(1) ? `So do the ${n(1)} thick edges.` : 'No edge does.'} A full corner is in, and an empty one is out.${out.length ? ' The dashed edges are out.' : ''}`;
  return [320, 186, `A box with three directions. In it: ${yes.length ? and(yes) : 'no'} face${yes.length === 1 ? '' : 's'}. Not in it: ${out.length ? and(out) : 'none'}.`, body, `${words} The pale lines are the next box to the right.`];
}
/** The field ((1 − r²)², 0, 0) inside the ball of radius 1, and 0 outside: ∫|Du|^k over space. Only one coordinate changes, so the size of Du is the slope in r. */
export const steepness = (k, n = 20000) => { let s = 0; for (const i of upTo(n)) { const r = (i + 0.5) / n; s += ((4 * r * (1 - r * r)) ** k * 4 * Math.PI * r * r) / n; } return s; };
function brackets({ C }) {
  if (!(Number.isInteger(C) && C >= 2 && C <= 5)) refuse('brackets')('"C" must be a whole number from 2 to 5, because 1³ = 1 hides the difference');
  const I = steepness(2), rows = [['(C · ∫ |Du|²)³', (C * I) ** 3], ['C · ∫ (|Du|²)³', C * steepness(6)], ['C · (∫ |Du|²)³', C * I ** 3]].map(([s, v]) => [s, dec(v, 0)]);
  if (new Set(rows.map((r) => r[1])).size < 3) refuse('brackets')('two of the values are the same');
  return [320, 128, `Three formulas with their values: ${and(rows.map(([s, v]) => `${s} is about ${v}`))}.`, rows.map(([s, v], i) => cell(6, 6 + i * 40, 196, 32, s, 'in') + text(220, 27 + i * 40, '≈') + text(236, 27 + i * 40, v, 'num', 'start')).join(''),
    `Three places for the third power, with C = ${C} and one example field u. For it, ∫ |Du|² is about ${dec(I, 2)}. The three values differ. Only one of these formulas is in the Lean.`];
}

export const geometry = {
  cube: { needs: [], draw: cube },
  brackets: { needs: ['C'], about: () => ['C * (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ 3'], draw: brackets },
  triangulation: { needs: ['show'], shows: Object.keys(TRIANGLES), about: (p) => [TRIANGLES[p.show]], draw: triangulation },
  shadows: { needs: ['sides', 'show'], shows: ['pairs', 'left', 'right', 'both'], about: () => ['f x y * g y z * h x z', '(∫⁻ x, ∫⁻ y, f x y ^ 2) * (∫⁻ y, ∫⁻ z, g y z ^ 2) * ∫⁻ x, ∫⁻ z, h x z ^ 2'], draw: shadows },
  length: { needs: ['coords'], about: () => ['EuclideanSpace ℝ (Fin n)'], draw: length },
  stretch: { needs: ['matrix'], about: () => ['‖fderiv ℝ u x‖'], draw: stretch },
};
