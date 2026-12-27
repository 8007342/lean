// Pictures for the cards about bars on a board (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption]. A bar is { up, r, c }, with rows and columns counted from 0.
import { and, refuse, text, upTo } from './base.mjs';
import { need } from './spin.mjs';

const FLAT = 'B = {p | p.1 = r ∧ c ≤ p.2 ∧ p.2 < c + k}', UPRIGHT = 'B = {p | p.2 = c ∧ r ≤ p.1 ∧ p.1 < r + k}', INSIDE = '(∀ B ∈ T, ∀ p ∈ B, p.1 < a ∧ p.2 < b)', ONCE = '∀ r < a, ∀ c < b, ∃! B, B ∈ T ∧ (r, c) ∈ B', CLAIM = 'CanTile a b k ↔ k ∣ a ∨ k ∣ b';
const flat = (r, c) => ({ up: false, r, c }), upright = (r, c) => ({ up: true, r, c });
/** The squares of a bar, as [row, column]. */
export const squares = (B, k) => upTo(k).map((i) => (B.up ? [B.r + i, B.c] : [B.r, B.c + i]));
/** How many bars each square of the board is in, row by row, and how many squares of the bars stick out. */
export const covered = (T, a, b, k) => { const n = upTo(a).map(() => Array(b).fill(0)); let out = 0; for (const [r, c] of T.flatMap((B) => squares(B, k))) if (r < a && c < b) n[r][c]++; else out++; return { n, out }; };
export const tiles = (T, a, b, k) => { const { n, out } = covered(T, a, b, k); return !out && n.flat().every((x) => x === 1); };
/** The tests of lean/LeanBoard/Bars/Attack.lean: `mixed` has 3 rows, 2 columns and bars of 2. `overlap` has 1 row and 3 columns. */
export const MIXED = [flat(0, 0), upright(1, 0), upright(1, 1)], OVERLAP = [flat(0, 0), flat(0, 1)], GAP = [flat(0, 0)], OUT = [flat(0, 0), flat(0, 2)], FITS = OUT;
/** The colours of the second proof (Bars/Colours.lean), and how often each is on the board. */
export const colour = (r, c, k) => (r + c) % k;
export const counts = (a, b, k) => { const n = Array(k).fill(0); for (const r of upTo(a)) for (const c of upTo(b)) n[colour(r, c, k)]++; return n; };
/** Cut strips of the width k off, from the right and then from the bottom, and lay bars across them. A corner is left. */
export const cut = (a, b, k) => { const t = b % k, s = a % k, T = []; for (let c = t; c < b; c += k) for (const r of upTo(a)) T.push(flat(r, c)); for (let r = s; r < a; r += k) for (const c of upTo(t)) T.push(upright(r, c)); return { s, t, T }; };

const board = (x, y, a, b, w) => `<path class="line" d="${upTo(a + 1).map((i) => `M${x} ${y + i * w}h${b * w}`).join('')}${upTo(b + 1).map((i) => `M${x + i * w} ${y}v${a * w}`).join('')}"/>`;
const drawBar = (B, k, x, y, w, cls = 'in', gap = 4, dy = 0, less = 0) => `<rect class="${cls}" x="${x + B.c * w + gap}" y="${y + B.r * w + gap + dy}" width="${(B.up ? 1 : k) * w - 2 * gap}" height="${(B.up ? k : 1) * w - 2 * gap - less}" rx="5"/>`;
const times = (n) => ['never', 'once', 'twice'][n] ?? `${n} times`;

function twobars(_, lean) {
  need('twobars', lean, FLAT, UPRIGHT); const k = 3, F = flat(0, 1), U = upright(1, 5), [a, b, w, x, y] = [4, 6, 36, 70, 34], list = (l) => and(l.map(String));
  return [320, 188, `A board with the rows 0 to ${a - 1} and the columns 0 to ${b - 1}. A flat bar and an upright bar of ${k} squares lie on it.`, board(x, y, a, b, w) + upTo(b).map((c) => text(x + c * w + w / 2, y - 8, String(c))).join('') + upTo(a).map((r) => text(x - 10, y + r * w + 23, String(r), '', 'end')).join('') + text(x - 10, y - 8, 'column', '', 'end') + text(4, y + 23, 'row', '', 'start') + drawBar(F, k, x, y, w) + drawBar(U, k, x, y, w, 'hit'),
    `An example with k = ${k}. The flat bar lies in row ${F.r}, in the columns ${list(squares(F, k).map((p) => p[1]))}. The upright bar stands in column ${U.c}, in the rows ${list(squares(U, k).map((p) => p[0]))}.`];
}
const KEPT = {
  out: () => { if (!tiles(FITS, 1, 4, 2) || !covered(OUT, 1, 3, 2).out) refuse('kept')('one must fit and one must stick out'); return ['Two boards with one row. On the left, two bars of 2 squares lie on 4 squares. On the right, the same bars lie on 3 squares, and one sticks out.', 'What this keeps out: a bar that sticks out. Both times there are two bars of 2 squares. The board on the right has only 3 squares.', [[10, 4, FITS, 'allowed'], [178, 3, OUT, 'not allowed']]]; },
  once: () => { const g = covered(GAP, 1, 3, 2).n[0], o = covered(OVERLAP, 1, 3, 2).n[0]; if (!g.includes(0) || !o.includes(2)) refuse('kept')('one square must be free, and one must be in two bars'); return ['Two boards with one row of 3 squares. On the left one bar of 2 squares, and a free square. On the right two bars that lie over each other in the middle square.', 'What this keeps out: a gap, and an overlap. On the left the last square is in no bar. On the right the middle square is in two bars.', [[20, 3, GAP, 'a gap'], [178, 3, OVERLAP, 'an overlap']]]; },
};
function kept(p, lean) {
  if (!KEPT[p.show]) refuse('kept')(`show must be one of ${Object.keys(KEPT).join(', ')}`); need('kept', lean, p.show === 'out' ? INSIDE : ONCE); const [alt, caption, boards] = KEPT[p.show](), w = 34;
  return [320, 90, alt, boards.map(([x, b, T, label]) => board(x, 20, 1, b, w) + T.map((B, i) => (T === OVERLAP ? drawBar(B, 2, x, 20, w, i ? 'hit' : 'in', 4, i ? 9 : 0, 9) : drawBar(B, 2, x, 20, w, B.c + 2 > b ? 'bad' : 'in'))).join('') + text(x + (b * w) / 2, 82, label, 'num')).join(''), caption];
}
function mixture(_, lean) {
  need('mixture', lean, 'CanTile a b k'); if (!tiles(MIXED, 3, 2, 2)) refuse('mixture')('the bars must tile the board'); const w = 40, x = 120, y = 12;
  return [320, 144, 'A board with 3 rows and 2 columns. One flat bar fills the first row. Two upright bars fill the other two rows.', board(x, y, 3, 2, w) + MIXED.map((B) => drawBar(B, 2, x, y, w, B.up ? 'hit' : 'in')).join(''),
    'An example with a = 3, b = 2 and k = 2. One bar lies flat, and two stand upright. So the board is covered.'];
}
const paint = (x, y, a, b, w, k, number = true) => upTo(k).map((q) => `<path class="t${q}" d="${upTo(a).flatMap((r) => upTo(b).filter((c) => colour(r, c, k) === q).map((c) => `M${x + c * w} ${y + r * w}h${w}v${w}h-${w}z`)).join('')}"/>`).join('') + (number ? upTo(a).flatMap((r) => upTo(b).map((c) => text(x + c * w + w / 2, y + r * w + w / 2 + 5, String(colour(r, c, k))))).join('') : '');
export const SIX = { a: 6, b: 6, k: 4 };
function tones(_, lean) {
  need('tones', lean, CLAIM); const { a, b, k } = SIX, n = counts(a, b, k), w = 27, x = 8, y = 10, B = flat(2, 1), on = squares(B, k).map(([r, c]) => colour(r, c, k)); if (new Set(n).size === 1 || new Set(on).size !== k) refuse('tones')('a bar must have each colour once, and the board not equally often');
  return [320, 180, `A board with ${a} rows and ${b} columns in ${k} colours, numbered 0 to ${k - 1}, in slanting stripes. One bar of ${k} squares is marked. The colours occur ${and(n.map(String))} times.`, paint(x, y, a, b, w, k) + board(x, y, a, b, w) + `<rect class="line strong" x="${x + B.c * w}" y="${y + B.r * w}" width="${k * w}" height="${w}"/>` + n.map((v, q) => `<rect class="t${q}" x="196" y="${20 + 36 * q}" width="24" height="24"/>${text(208, 37 + 36 * q, String(q))}${text(230, 37 + 36 * q, `${v} times`, 'num', 'start')}`).join(''),
    `A second proof, by colours, for ${a} rows and ${b} columns. Each bar of ${k} squares covers every colour once. But the colours occur ${and(n.map(String))} times.`];
}
export const LARGE = { a: 10, b: 7, k: 4 };
function cutoff(_, lean) {
  need('cutoff', lean, CLAIM); const { a, b, k } = LARGE, { s, t, T } = cut(a, b, k), n = counts(s, t, k), w = 22, x = 14, y = 10; if (!s || !t || s > t) refuse('cutoff')('a corner must be left');
  return [320, 242, `A board with ${a} rows and ${b} columns. Bars of ${k} squares fill strips at the right and below. A corner with ${s} rows and ${t} columns is left, with the colours ${upTo(s).map((r) => upTo(t).map((c) => colour(r, c, k)).join(', ')).join(' and ')}.`, paint(x, y, s, t, w, k) + board(x, y, a, b, w) + T.map((B) => drawBar(B, k, x, y, w, B.up ? 'hit' : 'in', 3)).join('') + `<rect class="line strong" x="${x}" y="${y}" width="${t * w}" height="${s * w}"/>` + text(184, 28, 'in the corner:', '', 'start') + n.map((v, q) => `<rect class="t${q}" x="184" y="${40 + 30 * q}" width="22" height="22"/>${text(195, 56 + 30 * q, String(q))}${text(216, 56 + 30 * q, times(v), 'num', 'start')}`).join(''),
    `The second proof, by colours, for ${a} rows, ${b} columns and k = ${k}. Cut off strips that bars can fill. In the corner that is left, the colour ${t - 1} is there ${times(n[t - 1])}, and ${k - 1} only ${times(n[k - 1])}.`];
}
export const bars = Object.fromEntries(Object.entries({ twobars, kept, mixture, tones, cutoff }).map(([k, draw]) => [k, { needs: k === 'kept' ? ['show'] : [], draw }]));
