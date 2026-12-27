// Pictures for the cards about bricks in boxes (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Every filling is checked cell by cell with the rules of Defs/Bricks.lean. Each type gives [width, height, text alternative, drawing, caption].
// A brick in a box is { p: first cell, s: lengths in each direction }. Cells are counted from 0.
import { and, refuse, text, upTo } from './base.mjs';
import { need } from './spin.mjs';

const BRICK = '∃ (σ : Equiv.Perm (Fin n)) (p : Fin n → ℕ), ∀ x, x ∈ B ↔ ∀ i, p i ≤ x i ∧ x i < p i + a (σ i)', HARMONIC = '∀ i j, a i ∣ a j ∨ a j ∣ a i', MULTIPLE = '∃ σ : Equiv.Perm (Fin n), ∀ i, a (σ i) ∣ A i';
const FILLS = '(∀ B ∈ T, IsBrick a B) ∧ (∀ B ∈ T, ∀ x ∈ B, ∀ i, x i < A i) ∧ ∀ x, (∀ i, x i < A i) → ∃! B, B ∈ T ∧ x ∈ B', SIDES = '(n : ℕ) (a : Fin n → ℕ) (ha : ∀ i, 0 < a i)';
const ONE = '(Harmonic a ↔ ∀ A : Fin n → ℕ, (∀ i, 0 < A i) → Fills a A → IsMultiple a A)', TWO = '(Harmonic a → ∀ A : Fin n → ℕ, (∀ i, 0 < A i) → (Fills a A ↔ IsMultiple a A))', SOME = '(¬ Harmonic a → ∃ A : Fin n → ℕ, (∀ i, 0 < A i) ∧ Fills a A ∧ ¬ IsMultiple a A)';
const f1 = (x) => String(Math.round(x * 10) / 10), by = (a) => a.join(' by '), product = (a) => a.reduce((x, y) => x * y, 1);
export const perms = (k) => (k ? perms(k - 1).flatMap((p) => upTo(k).map((i) => [...p.slice(0, i), k - 1, ...p.slice(i)])) : [[]]);
/** The definitions of Defs/Bricks.lean. */
export const harmonic = (a) => a.every((x) => a.every((y) => y % x === 0 || x % y === 0));
export const match = (a, A) => perms(a.length).find((s) => s.every((j, i) => A[i] % a[j] === 0));
export const isTurn = (a, s) => perms(a.length).some((p) => p.every((j, i) => a[j] === s[i]));
export const cells = ({ p, s }) => s.reduce((t, len, i) => t.flatMap((x) => upTo(len).map((k) => [...x, p[i] + k])), [[]]);
export function fills(a, A, T) { const C = T.flatMap(cells); return T.every((b) => isTurn(a, b.s)) && C.every((x) => x.every((v, i) => v >= 0 && v < A[i])) && new Set(C.map(String)).size === C.length && C.length === product(A); }
/** All bricks the same way, in straight rows. */
export const rows = (s, A) => A.reduce((T, len, i) => T.flatMap((p) => upTo(len / s[i]).map((k) => [...p, k * s[i]])), [[]]).map((p) => ({ p, s }));
/** u bricks in a row and v turned ones: a box of u + v by u * v. */
export const strips = (u, v) => [...upTo(u).map((i) => ({ p: [0, i * v], s: [u, v] })), ...upTo(v).map((i) => ({ p: [u, i * u], s: [v, u] }))];
/** Can the brick a fill the box A in the plane? Tries every way. */
export function search(a, A) {
  if (product(A) % product(a)) return null; const on = upTo(A[0]).map(() => Array(A[1]).fill(false)), T = [];
  const go = () => { const r = on.findIndex((row) => row.includes(false)); if (r < 0) return true; const c = on[r].indexOf(false); for (const s of [a, [...a].reverse()]) { const b = { p: [r, c], s }, C = cells(b); if (!C.every(([x, y]) => x < A[0] && y < A[1] && !on[x][y])) continue; for (const [x, y] of C) on[x][y] = true; T.push(b); if (go()) return true; T.pop(); for (const [x, y] of C) on[x][y] = false; } return false; };
  return go() ? T : null;
}
const sure = (type, a, A, T) => { if (!T || !fills(a, A, T)) refuse(type)('the bricks must fill the box'); return T; };

// Seen from a corner: the directions 1 and 2 go to the lower left and to the lower right, the direction 3 goes up.
const X = Math.cos(Math.PI / 6), corner = (x, y, u) => ([a, b, c]) => [x + (b - a) * X * u, y + ((a + b) / 2 - c) * u];
const plus = (p, d, k) => p.map((v, i) => v + d[i] * k), axis = (i, k) => [0, 1, 2].map((j) => (j === i ? k : 0)), M = (P) => P.map(([x, y], i) => `${i ? 'L' : 'M'}${f1(x)} ${f1(y)}`).join('');
function solid(V, { p, s }, cls = ['t0', 'in', 't1']) {
  const face = (from, i, j, c) => { const at = (a, b) => V(plus(plus(from, axis(i, 1), a), axis(j, 1), b)), thin = [...upTo(s[i] - 1).map((k) => [at(k + 1, 0), at(k + 1, s[j])]), ...upTo(s[j] - 1).map((k) => [at(0, k + 1), at(s[i], k + 1)])]; const d = M([at(0, 0), at(s[i], 0), at(s[i], s[j]), at(0, s[j])]) + 'Z'; return `<path class="${c}" d="${d}"/>${thin.length ? `<path class="off" d="${thin.map(M).join('')}"/>` : ''}<path class="line" d="${d}"/>`; };
  return face(plus(p, axis(2, s[2]), 1), 0, 1, cls[0]) + face(plus(p, axis(0, s[0]), 1), 1, 2, cls[1]) + face(plus(p, axis(1, s[1]), 1), 0, 2, cls[2]);
}
const flat = (T, x, y, w, cls = () => 'in') => T.map((b) => `<rect class="${cls(b)}" x="${f1(x + w * b.p[1] + 1)}" y="${f1(y + w * b.p[0] + 1)}" width="${f1(w * b.s[1] - 2)}" height="${f1(w * b.s[0] - 2)}" rx="3"/>`).join('');
const grid = (A, x, y, w) => `<path class="off" d="${upTo(A[0] + 1).map((i) => `M${f1(x)} ${f1(y + w * i)}h${f1(w * A[1])}`).join('')}${upTo(A[1] + 1).map((i) => `M${f1(x + w * i)} ${f1(y)}v${f1(w * A[0])}`).join('')}"/>`;

function brickturned(_, lean) {
  need('brickturned', lean, BRICK); const a = [2, 3], at = [[1, 0], [1, 4]], T = [{ p: at[0], s: [2, 3] }, { p: at[1], s: [3, 2] }], A = [5, 7], w = 30; if (!T.every((b) => isTurn(a, b.s))) refuse('brickturned')('both must be bricks');
  return [320, 180, `A plane of cells with ${A[0]} rows and ${A[1]} columns, numbered from 0. One brick begins at the cell (1, 0), with 2 rows and 3 columns. The other one begins at (1, 4), with 3 rows and 2 columns.`, grid(A, 56, 24, w) + flat(T, 56, 24, w, (b) => (b === T[0] ? 'in' : 'hit')) + T.map((b) => `<circle class="line thick" cx="${56 + w * (b.p[1] + 0.5)}" cy="${24 + w * (b.p[0] + 0.5)}" r="8"/>`).join('') + upTo(A[1]).map((i) => text(56 + w * (i + 0.5), 17, String(i), 'num')).join('') + upTo(A[0]).map((i) => text(48, 24 + w * (i + 0.5) + 5, String(i), 'num', 'end')).join(''),
    `An example in the plane: bricks with the sides a = (${a.join(', ')}). The blue one is not turned, and the yellow one is. A ring marks the cell p where each brick begins.`];
}
function brickfill(_, lean) {
  need('brickfill', lean, FILLS); const a = [2, 3], A = [5, 6], T = sure('brickfill', a, A, strips(2, 3)), w = 30;
  return [320, 166, `A box with ${A[0]} rows of ${A[1]} cells. ${T.length} bricks of ${by(a)} fill it: two in the upper two rows, and three turned ones in the lower three rows.`, flat(T, 70, 8, w, (b) => (b.p[0] ? 'hit' : 'in')) + grid(A, 70, 8, w),
    `An example in the plane: a box of ${by(A)}, filled with ${T.length} bricks of ${by(a)}. The three yellow ones are turned. Each cell is in exactly one brick.`];
}
function brickrows(_, lean) {
  need('brickrows', lean, MULTIPLE); const a = [1, 2, 4], A = [3, 4, 4], s = match(a, A), T = sure('brickrows', a, A, rows(s.map((j) => a[j]), A)), V = corner(160, 84, 20);
  return [320, 162, `A box of ${by(A)} cells, seen from a corner. ${T.length} bricks of ${by(a)} fill it, and all lie the same way.`, T.map((b) => solid(V, b)).join(''),
    `An example in space: the box ${by(A)} and the brick ${by(a)}. ${s.map((j, i) => `${a[j]} divides ${A[i]}`).join(', ')}. So the box is a multiple, and ${T.length} bricks fill it, all the same way.`];
}
function brickchain(_, lean) {
  need('brickchain', lean, HARMONIC); const S = [[1, 2, 4], [1, 5, 5], [2, 6, 12], [1, 2, 3]], broken = (b) => b.flatMap((x, i) => b.slice(i + 1).filter((y) => y % x && x % y).map((y) => `${x} and ${y}`));
  return [320, 146, S.map((b) => `${by(b)}: ${harmonic(b) ? 'harmonic' : `not harmonic, because of ${broken(b)[0]}`}`).join('. ') + '.', S.map((b, i) => { const y = 20 + 35 * i; return b.map((x, j) => `<rect class="${harmonic(b) ? 'in' : 'off'}" x="${6 + 46 * j}" y="${y - 14}" width="38" height="28" rx="5"/>${text(25 + 46 * j, y + 5, String(x), 'num')}`).join('') + text(154, y + 5, harmonic(b) ? 'harmonic' : `not: ${broken(b)[0]}`, 'num', 'start'); }).join(''),
    `The three sides of four bricks. In the last one, neither of the sides ${broken(S[3])[0]} divides the other. In the others the smaller of any two sides divides the larger one.`];
}
function bricksides(_, lean) {
  need('bricksides', lean, SIDES); const a = [2, 4, 1];
  return [320, 118, `Two bricks. One in the plane, with the sides 2 and 3, and one in space, with the sides 1, 2 and 4.`, text(70, 16, 'n = 2', 'num') + grid([2, 3], 25, 34, 30) + flat([{ p: [0, 0], s: [2, 3] }], 25, 34, 30) + text(236, 16, 'n = 3', 'num') + solid(corner(218, 40, 22), { p: [0, 0, 0], s: a }),
    'Two examples: a brick of 2 by 3 in the plane, and one of 1 by 2 by 4 in space. The claim allows any whole sides from 1 on, and any number n of directions.'];
}
const small = (a, most, top, w) => upTo(most).flatMap((r) => upTo(most).map((c) => { const A = [r + 1, c + 1], m = !!match(a, A), T = search(a, A); if (T) sure('brickplane', a, A, T); if (m && !T) refuse('brickplane')('a multiple can be filled'); return { A, m, f: !!T, x: 90 + w * c, y: top + w * r }; }));
const mark = ({ m, f, x, y }, w) => `<rect class="${f ? (m ? 'in' : 'hit') : 'off'}" x="${x + 1}" y="${y + 1}" width="${w - 2}" height="${w - 2}"/>${f ? (m ? `<path class="line strong" d="M${x + w / 2 - 3} ${y + w / 2}h6"/>` : `<path class="line thick" d="M${x + w / 2 - 4} ${y + w / 2 - 4}l8 8m0 -8l-8 8"/>`) : ''}`;
function brickboth(_, lean) {
  need('brickboth', lean, ONE); const a = [2, 4], b = [2, 3], most = 8, R = [a, b].map((x) => small(x, most, 0, 1).filter((y) => y.f)), other = R.map((r) => r.filter((x) => !x.m).length); if (other[0] || !other[1]) refuse('brickboth')('the two bricks must differ');
  const S = [a, b].map((x, i) => { const w = 17; return small(x, most, 38, w).map((y) => mark({ ...y, x: y.x === undefined ? 0 : 20 + 160 * i + w * (y.A[1] - 1) }, w)).join('') + text(20 + 160 * i + 68, 14, `brick ${by(x)}`, 'num') + upTo(most).map((j) => text(20 + 160 * i + w * (j + 0.5), 32, String(j + 1), 'num') + text(16 + 160 * i, 38 + w * (j + 0.5) + 5, String(j + 1), 'num', 'end')).join(''); });
  return [320, 180, `Two tables of the boxes in the plane with sides from 1 to ${most}. For the brick ${by(a)}, all ${R[0].length} boxes that can be filled are multiples. For the brick ${by(b)}, ${other[1]} of the ${R[1].length} boxes that can be filled are not.`, S.join(''),
    `Boxes with sides from 1 to ${most}, found by trying every way. Blue with a dash: filled, and a multiple. Yellow with a cross: filled, but no multiple. The brick ${by(a)} is harmonic, and ${by(b)} is not.`];
}
function brickcube(_, lean) {
  need('brickcube', lean, TWO); const a = [1, 2, 4], C = [6, 6, 6]; if (!harmonic(a) || match(a, C) || product(C) % product(a)) refuse('brickcube')('the volume must fit, and the cube must not be a multiple');
  return [320, 186, `A cube of ${by(C)} cells and a brick of ${by(a)}. The volumes are ${product(C)} and ${product(a)}.`, solid(corner(104, 92, 14), { p: [0, 0, 0], s: C }, ['t0', 't2', 't2']) + solid(corner(254, 112, 14), { p: [0, 0, 0], s: [1, 4, 2] }) + text(104, 182, `volume ${product(C)}`, 'num') + text(262, 182, `volume ${product(a)}`, 'num'),
    `The brick ${by(a)} is harmonic. The volume of the cube is ${product(C) / product(a)} times that of the brick. But 4 divides no side of the cube, so it is no multiple. The claim says: these bricks cannot fill it.`];
}
function bricksome(_, lean) {
  need('bricksome', lean, SOME); const a = [1, 2, 3], A = [1, 5, 6], T = strips(2, 3).map(({ p, s }) => ({ p: [0, ...p], s: [1, ...s] })); sure('bricksome', a, A, T); if (harmonic(a) || match(a, A)) refuse('bricksome')('the box must be no multiple');
  const V = corner(148, 24, 21), up = T.map(({ p, s }) => ({ p: [p[1], p[2], 0], s: [s[1], s[2], 1] }));
  return [320, 160, `A flat box of ${by(A)} cells, seen from a corner. ${T.length} bricks of ${by(a)} fill it, two in one strip and three turned ones in the other.`, up.map((b) => solid(V, b, b.p[0] ? ['hit', 't2', 't2'] : ['t0', 'in', 't1'])).join(''),
    `An example: the brick ${by(a)} is not harmonic. ${T.length} bricks fill the box ${by(A)}, two in one strip and three in the other. The box is no multiple, because neither 2 nor 3 divides 1 or 5.`];
}
export const bricks = Object.fromEntries(Object.entries({ brickturned, brickfill, brickrows, brickchain, bricksides, brickboth, brickcube, bricksome }).map(([k, draw]) => [k, { needs: [], draw }]));
