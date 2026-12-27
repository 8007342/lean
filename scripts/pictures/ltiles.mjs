// Pictures for the cards about boards covered by L-shaped tiles (openspec/changes/human-proof-cards/design.md, section 4). The rules are
// those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Two coverings are read from lean/LeanBoard/Tromino/{Test,Attack}.lean, the others are made here, and all are tried again with the definitions
// of Defs/LTiles.lean. Each type gives [width, height, text alternative, drawing, caption]. A square is [row, column], counted from 0.
import { and, dot, refuse, text, upTo } from './base.mjs';
import { need } from './spin.mjs';
import { read } from '../site-lib.mjs';

const BLOCK = '{(r, c), (r, c + 1), (r + 1, c), (r + 1, c + 1)}', TILE = '∃ r c, ∃ s ∈ block r c, t = (block r c).erase s', ALWAYS = '∀ r < m, ∀ c < n, ∃ T, Covers m n (r, c) T';
const COVERS = '(∀ t ∈ T, IsL t) ∧ (∀ t ∈ T, ∀ s ∈ t, s.1 < m ∧ s.2 < n ∧ s ≠ hole) ∧ ∀ r < m, ∀ c < n, (r, c) ≠ hole → ∃! t, t ∈ T ∧ (r, c) ∈ t';
const PART1 = '(∀ m n, 2 ≤ m → m ≤ n → (AlwaysCovered m n ↔ m * n % 3 = 1 ∧ m ≠ 5 ∧ (m = 2 → n = 2)))', PART2 = '∀ n, AlwaysCovered (2 ^ n) (2 ^ n)';
const same = ([a, b], [c, d]) => a === c && b === d, name = ([r, c]) => `(${r}, ${c})`, has = (t, s) => t.some((x) => same(x, s));
/** The definitions of Defs/LTiles.lean. */
export const block = (r, c) => [[r, c], [r, c + 1], [r + 1, c], [r + 1, c + 1]];
const corner = (t) => [Math.min(...t.map((s) => s[0])), Math.min(...t.map((s) => s[1]))];
export const isL = (t) => { const b = block(...corner(t)); return t.length === 3 && b.filter((s) => has(t, s)).length === 3; };
export const squares = (m, n) => upTo(m).flatMap((r) => upTo(n).map((c) => [r, c]));
export const covers = (m, n, hole, T) => T.every(isL) && T.every((t) => t.every((s) => s[0] < m && s[1] < n && !same(s, hole))) && squares(m, n).every((s) => same(s, hole) || T.filter((t) => has(t, s)).length === 1);
/** The answer of part 1, for 2 ≤ m ≤ n. */
export const always = (m, n) => (m * n) % 3 === 1 && m !== 5 && (m !== 2 || n === 2);
/** A tile as in Rectangles.lean: the block at (r, c) without its square number d. */
const tileOf = (r, c, d) => block(r, c).filter((_, i) => i !== d);
/** Cut a board with the side k into quarters, and lay one tile in the middle. The first tile of the list is the one in the middle. */
export function quarters(k, hole, r = 0, c = 0) {
  if (k === 1) return []; const h = k / 2, mid = block(r + h - 1, c + h - 1), part = (s) => (s[0] >= r + h ? 2 : 0) + (s[1] >= c + h ? 1 : 0), d = part(hole);
  return [mid.filter((_, i) => i !== d), ...[0, 1, 2, 3].flatMap((i) => quarters(h, i === d ? hole : mid[i], r + (i > 1 ? h : 0), c + (i % 2 ? h : 0)))];
}
/** A covering by trial, or null if there is none. */
export function search(m, n, hole) {
  const full = Array(m * n).fill(false), T = []; full[hole[0] * n + hole[1]] = true;
  const go = () => { const i = full.indexOf(false); if (i < 0) return true; const r = Math.floor(i / n), c = i % n; for (const [x, y, d] of [[r, c, 1], [r, c, 2], [r, c, 3], [r, c - 1, 0]]) { const t = tileOf(x, y, d); if (t.some(([a, b]) => a >= m || b < 0 || b >= n || full[a * n + b])) continue; for (const [a, b] of t) full[a * n + b] = true; T.push(t); if (go()) return true; T.pop(); for (const [a, b] of t) full[a * n + b] = false; } return false; };
  return go() ? T : null;
}
/** The covering of 4 by 4 without (1, 2), written out in Test.lean, and that of 5 by 5 without a corner, in Attack.lean. */
export function written(which) {
  const [file, start] = which === 'four' ? ['Test', 'def tiles4x4 :'] : ['Attack', 'theorem five_corner :'], s = read(`lean/LeanBoard/Tromino/${file}.lean`), at = s.indexOf(start); if (at < 0) refuse('ltiling')(`“${start}” is not in ${file}.lean`);
  if (which === 'four') return [...s.slice(at, s.indexOf('theorem', at)).matchAll(/\{\((\d), (\d)\), \((\d), (\d)\), \((\d), (\d)\)\}/g)].map((m) => [[+m[1], +m[2]], [+m[3], +m[4]], [+m[5], +m[6]]]);
  return [...s.slice(at).match(/ts := \[([^\]]*)\]/)[1].matchAll(/\((\d), (\d), (\d)\)/g)].map((m) => tileOf(+m[1], +m[2], +m[3]));
}

const f1 = (x) => String(Math.round(x * 10) / 10);
/** A board with its corner at (x, y) and squares of side w. */
const board = (m, n, x, y, w) => ({ at: (s) => [x + w * s[1] + w / 2, y + w * s[0] + w / 2], grid: `<path class="off" d="${upTo(m + 1).map((i) => `M${f1(x)} ${f1(y + i * w)}h${f1(n * w)}`).join('')}${upTo(n + 1).map((i) => `M${f1(x + i * w)} ${f1(y)}v${f1(m * w)}`).join('')}"/>`,
  tile(t, cls = 'in', k = w / 11) { const [r, c] = corner(t), out = block(r, c).findIndex((s) => !has(t, s)), P = [[k, k], [2 * w - k, k], [2 * w - k, w - k], [w - k, w - k], [w - k, 2 * w - k], [k, 2 * w - k]]; const q = P.map(([a, b]) => [x + w * c + (out % 2 ? a : 2 * w - a), y + w * r + (out > 1 ? b : 2 * w - b)]); return `<path class="${cls}" d="${q.map(([a, b], i) => `${i ? 'L' : 'M'}${f1(a)} ${f1(b)}`).join('')}Z"/>`; },
  hole(s) { const [a, b] = this.at(s), k = w * 0.28; return `<path class="line strong" d="M${f1(a - k)} ${f1(b - k)}L${f1(a + k)} ${f1(b + k)}M${f1(a - k)} ${f1(b + k)}L${f1(a + k)} ${f1(b - k)}"/>`; } });
const tell = (T) => T.map((t) => t.map(name).join(' ')).join('; '), sure = (type, m, n, hole, T) => { if (!T || !covers(m, n, hole, T)) refuse(type)('the tiles must cover the board'); return T; };

function lblock(_, lean) {
  need('lblock', lean, BLOCK); const L = ['(r, c)', '(r, c + 1)', '(r + 1, c)', '(r + 1, c + 1)'], w = 92;
  return [320, 118, 'A block of two rows and two columns. In the first row the squares (r, c) and (r, c + 1). In the second row the squares (r + 1, c) and (r + 1, c + 1).', upTo(4).map((i) => `<rect class="in" x="${68 + w * (i % 2)}" y="${10 + 50 * (i >> 1)}" width="${w}" height="50"/>${text(68 + w * (i % 2) + w / 2, 40 + 50 * (i >> 1), L[i])}`).join(''),
    'The four squares of the block. The first number is the row, counted downwards. The second one is the column.'];
}
function lturns(_, lean) {
  need('lturns', lean, TILE); const T = upTo(4).map((d) => tileOf(0, 0, d)); if (!T.every(isL)) refuse('lturns')('all four must be tiles');
  return [320, 74, `Four tiles. Each is a block of 2 by 2 without one square: ${and(block(0, 0).map((s) => ['the upper left one', 'the upper right one', 'the lower left one', 'the lower right one'][s[0] * 2 + s[1]]))}.`, T.map((t, d) => { const b = board(2, 2, 14 + 80 * d, 10, 26); return b.grid + b.tile(t) + b.hole(block(0, 0)[d]); }).join(''),
    'All four L-shaped tiles, one for each square that is left out of the block. The cross marks the square that is left out.'];
}
function ltiling(_, lean) {
  need('ltiling', lean, COVERS); const hole = [1, 2], T = sure('ltiling', 4, 4, hole, written('four')), b = board(4, 4, 84, 8, 38);
  return [320, 168, `A board of 4 by 4 without the square ${name(hole)}. ${T.length} L-shaped tiles cover the rest: ${tell(T)}.`, b.grid + T.map((t) => b.tile(t)).join('') + b.hole(hole),
    `One example from our Lean files: 4 by 4 without the square ${name(hole)}, marked with a cross. ${T.length} tiles cover the other ${3 * T.length} squares.`];
}
function lholes(_, lean) {
  need('lholes', lean, ALWAYS); const all = squares(4, 4), w = 15;
  return [320, 308, `Sixteen small boards of 4 by 4. In each one another square is missing, and ${(all.length - 1) / 3} tiles cover the rest.`, all.map((h) => { const b = board(4, 4, 10 + 80 * h[1], 8 + 76 * h[0], w); return b.grid + sure('lholes', 4, 4, h, quarters(4, h)).map((t) => b.tile(t)).join('') + b.hole(h); }).join(''),
    `The board of 4 by 4 has ${all.length} squares, so there are ${all.length} choices. For each one the picture shows a covering of the rest.`];
}
export const TABLE = { from: 2, rows: 8, columns: 13 };
function ltable(_, lean) {
  need('ltable', lean, PART1); const { from, rows, columns } = TABLE, w = 21, left = 46, top = 36, yes = [];
  const body = upTo(rows - from + 1).flatMap((i) => { const m = from + i; return upTo(columns - m + 1).map((k) => { const n = m + k, x = left + w * (n - from), y = top + w * i, ok = always(m, n); if (ok) yes.push(`${m} by ${n}`); return `<rect class="${ok ? 'hit' : 'off'}" x="${x + 1}" y="${y + 1}" width="${w - 2}" height="${w - 2}"/>${ok ? dot(x + w / 2, y + w / 2, 4) : ''}`; }); }).join('');
  return [320, top + w * (rows - from + 1) + 6, `A table of small boards. The claim says that these are always covered: ${and(yes)}. For the other boards in the table it says that they are not.`, body + upTo(columns - from + 1).map((i) => text(left + w * i + w / 2, 30, String(from + i), 'num')).join('') + upTo(rows - from + 1).map((i) => text(38, top + w * i + 15, String(from + i), 'num', 'end')).join('') + text(172, 13, 'n columns') + text(2, 30, 'rows', '', 'start'),
    'Boards with m rows and n columns. A yellow box with a dot: the claim says that every choice works. An empty box: it says that some choice does not.'];
}
function lfive(_, lean) {
  need('lfive', lean, PART1); const T = sure('lfive', 5, 5, [0, 0], written('five')), bad = [2, 1], l = board(5, 5, 8, 26, 28), r = board(5, 5, 172, 26, 28); if (search(5, 5, bad)) refuse('lfive')('the second board must have no covering');
  return [320, 172, `Two boards of 5 by 5. The left one misses the corner ${name([0, 0])}, and ${T.length} tiles cover the rest: ${tell(T)}. The right one misses the square ${name(bad)}, and no tiles are drawn.`, text(78, 16, 'one choice', 'num') + text(242, 16, 'another choice', 'num') + l.grid + T.map((t) => l.tile(t)).join('') + l.hole([0, 0]) + r.grid + r.hole(bad),
    `Two missing squares on 5 by 5. On the left ${T.length} tiles cover the rest. On the right the missing square is ${name(bad)}. A program tried all ways there and found none.`];
}
function lquarters(_, lean) {
  need('lquarters', lean, PART2); const hole = [2, 5], T = sure('lquarters', 8, 8, hole, quarters(8, hole)), b = board(8, 8, 76, 8, 21);
  return [320, 186, `A board of 8 by 8 without the square ${name(hole)}. ${T.length} tiles cover the rest. The tile in the middle has the squares ${and(T[0].map(name))}, one in each quarter without the cross.`, b.grid + T.map((t, i) => b.tile(t, i ? 'in' : 'hit')).join('') + b.hole(hole) + `<path class="line dash" d="M${76 + 84} 2V182M70 ${8 + 84}H250"/>`,
    `The board for n = 3: 8 by 8, and ${T.length} tiles. The dashed lines cut it into quarters. The yellow tile takes one square from each quarter without the cross.`];
}
export const ltiles = Object.fromEntries(Object.entries({ lblock, lturns, ltiling, lholes, ltable, lfive, lquarters }).map(([k, draw]) => [k, { needs: [], draw }]));
