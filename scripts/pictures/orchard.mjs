// Pictures for the cards about hidden trees in an orchard (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption]. The eye stands at (0, 0), x goes to the right and y goes up.
import { and, dot, lineTo, refuse, ring, text, upTo } from './base.mjs';
import { need } from './spin.mjs';

const SIZE = 'hidden_orchard_squares (k : ℕ)', CORNER = '∃ x y : ℕ, 0 < x ∧ 0 < y ∧', ALL = '∀ i < k, ∀ j < k,', NEARER = '∃ a b : ℕ, 0 < a ∧ a < x + i ∧ 0 < b ∧ b < y + j', LINE = 'a * (y + j) = b * (x + i)';
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
/** All trees that hide the tree (x, y), in the words of the statement, the nearest first. */
export const hiding = ([x, y]) => upTo(x - 1).map((i) => i + 1).flatMap((a) => upTo(y - 1).map((j) => j + 1).filter((b) => a * y === b * x).map((b) => [a, b]));
export const hiddenTree = ([x, y]) => gcd(x, y) > 1;
/** The trees of the square with k along each side and the first corner (x, y), in the order of i and then j. */
export const square = ([x, y], k) => upTo(k).flatMap((i) => upTo(k).map((j) => [x + i, y + j]));
/** The four hiding trees that the statement and `hidden_square_two_at_14_20` name. */
export const FOUR = [[7, 10], [2, 3], [3, 4], [5, 7]];
/** The nearest hidden squares with 2 and with 3 trees along each side. The test looks through all nearer places. */
export const NEAREST = { 2: [14, 20], 3: [1274, 1308] };
const name = ([a, b]) => `(${a}, ${b})`, eye = (x, y) => `<circle class="pt" cx="${x}" cy="${y}" r="7"/>` + dot(x, y, 3);

function sizes(_, lean) {
  need('sizes', lean, SIZE); const at = [24, 74, 144, 234];
  return [320, 112, 'Four blocks of trees, seen from above, with 1, 2, 3 and 4 trees along each side.', at.map((x0, n) => square([0, 0], n + 1).map(([i, j]) => dot(x0 + 20 * i, 76 - 20 * j, 4)).join('') + text(x0 + 10 * n, 102, `k = ${n + 1}`, 'num')).join(''),
    'Squares of trees from above, with k trees along each side. The claim is made for each of these sizes, and for all larger ones.'];
}
export const WIDE = 11, HIGH = 8, SIGHTS = [[1, 1], [2, 1], [1, 2], [3, 2], [4, 1]];
function orchard(_, lean) {
  need('orchard', lean, CORNER); const X = (x) => 28 + 25 * x, Y = (y) => 232 - 25 * y, all = upTo(WIDE).flatMap((i) => upTo(HIGH).map((j) => [i + 1, j + 1])), away = all.filter(hiddenTree);
  if (SIGHTS.some(hiddenTree) || !(away.length < all.length / 2)) refuse('orchard')('the lines must end at trees that can be seen');
  return [320, 260, `An orchard from above with ${all.length} trees in ${WIDE} columns and ${HIGH} rows. The eye is at the lower left. ${away.length} trees are hidden, drawn as rings. Lines go from the eye to some visible trees, and on to the hidden ones behind them.`,
    SIGHTS.map(([a, b]) => { const n = Math.min(Math.floor(WIDE / a), Math.floor(HIGH / b)); return lineTo([[X(a), Y(b)], [X(n * a), Y(n * b)]], 'line dash') + lineTo([[X(0), Y(0)], [X(a), Y(b)]], 'line'); }).join('') + all.map((p) => (hiddenTree(p) ? ring(X(p[0]), Y(p[1]), 4) : dot(X(p[0]), Y(p[1]), 4))).join('') + eye(X(0), Y(0)) + text(X(0) + 12, Y(0) + 18, 'you, at (0, 0)', 'num', 'start') + text(X(WIDE), Y(0) + 18, `${WIDE} columns, ${HIGH} rows`, '', 'end'),
    `The orchard from above. A full dot is a tree that you can see. A ring is a hidden tree. Here ${away.length} of ${all.length} trees are hidden.`];
}
function places(_, lean) {
  need('places', lean, 'x + i', 'y + j', ALL); const k = 3, X = (i) => 120 + 70 * i, Y = (j) => 156 - 50 * j, add = (v, n) => (n ? `${v} + ${n}` : v);
  return [320, 206, `A square of ${k} times ${k} trees. The columns are at x, x + 1 and x + 2. The rows are at y, y + 1 and y + 2.`, square([0, 0], k).map(([i, j]) => dot(X(i), Y(j), i || j ? 5 : 7)).join('') + upTo(k).map((i) => text(X(i), 184, add('x', i), 'num') + text(X(i), 202, `i = ${i}`)).join('') + upTo(k).map((j) => text(94, Y(j) + 5, add('y', j), 'num', 'end') + text(36, Y(j) + 5, `j = ${j}`)).join('') + text(X(0) + 12, Y(0) - 8, 'first corner', '', 'start'),
    `The square for k = ${k}. The numbers i and j run through ${and(upTo(k).map(String))}. This gives ${k} times ${k} = ${k * k} trees.`];
}
export const TREE = [4, 6], WRONG = [3, 4];
const paper = (X, Y, [w, h]) => upTo(w).flatMap((i) => upTo(h).map((j) => ring(X(i + 1), Y(j + 1), 3))).join('');
function nearer(_, lean) {
  need('nearer', lean, NEARER); const [x, y] = TREE, X = (v) => 60 + 32 * v, Y = (v) => 222 - 30 * v, all = (x - 1) * (y - 1);
  return [320, 252, `The tree ${name(TREE)} in an orchard. A box holds the ${all} trees with a from 1 to ${x - 1} and b from 1 to ${y - 1}.`, `<rect class="in" x="${X(0.5)}" y="${Y(y - 0.5)}" width="${32 * (x - 1)}" height="${30 * (y - 1)}"/>` + paper(X, Y, [6, 6]) + dot(X(x), Y(y), 6) + eye(X(0), Y(0)) + text(X(x) + 10, Y(y) - 10, name(TREE), 'num', 'start') + text(X(0) - 12, Y(0) + 5, 'you', 'num', 'end') + upTo(6).map((i) => text(X(i + 1), Y(0) + 5, String(i + 1))).join('') + upTo(6).map((j) => text(X(0), Y(j + 1) + 5, String(j + 1))).join(''),
    `Here the tree is ${name(TREE)}. The box holds all trees (a, b) with a below ${x} and b below ${y}. One of these must stand on the line to the tree.`];
}
function crossways(_, lean) {
  need('crossways', lean, LINE); const [x, y] = TREE, [[a, b]] = hiding(TREE), [c, d] = WRONG, X = (v) => 24 + 27 * v, Y = (v) => 190 - 27 * v; if (a * y !== b * x || c * y === d * x) refuse('crossways')('one tree must be on the line and the other not');
  const sum = (y0, t, [p, q], word) => text(170, y0, `${t} ${word}`, '', 'start') + text(170, y0 + 20, `${p} · ${y} = ${p * y}`, 'num', 'start') + text(170, y0 + 38, `${q} · ${x} = ${q * x}`, 'num', 'start');
  return [320, 206, `The tree ${name(TREE)}, and a straight line to it from the eye. The tree ${name([a, b])} is on the line, and ${name(WRONG)} is beside it.`, paper(X, Y, [4, 6]) + lineTo([[X(0), Y(0)], [X(x), Y(y)]], 'line') + dot(X(x), Y(y), 5) + dot(X(a), Y(b), 5) + `<circle class="pt" cx="${X(c)}" cy="${Y(d)}" r="6"/>` + eye(X(0), Y(0)) + text(X(x) + 10, Y(y) + 2, name(TREE), 'num', 'start') + text(X(a) + 8, Y(b) + 17, name([a, b]), 'num', 'start') + text(X(c) + 9, Y(d) + 17, name(WRONG), '', 'start')
    + sum(52, name([a, b]), [a, b], 'is on the line') + sum(134, name(WRONG), WRONG, 'is not'),
    `Does (a, b) stand on the line to ${name(TREE)}? Work out a times ${y} and b times ${x}. If they are the same, it does.`];
}
function foursights(_, lean) {
  need('foursights', lean, SIZE, NEARER, LINE); const trees = square(NEAREST[2], 2), X = (x) => 20 + 13 * x, Y = (y) => 296 - 13 * y; trees.forEach((t, i) => { if (!hiding(t).some((h) => String(h) === String(FOUR[i]))) refuse('foursights')('each tree must be hidden by its own'); });
  return [320, 316, `Four lines go from the eye to the trees ${and(trees.map(name))}. On each line stands a nearer tree: ${and(FOUR.map(name))}.`, trees.map((t, i) => lineTo([[X(FOUR[i][0]), Y(FOUR[i][1])], [X(t[0]), Y(t[1])]], 'line dash') + lineTo([[X(0), Y(0)], [X(FOUR[i][0]), Y(FOUR[i][1])]], 'line')).join('') + trees.map(([x, y]) => ring(X(x), Y(y), 5)).join('') + FOUR.map(([a, b]) => dot(X(a), Y(b), 5) + text(X(a) + 10, Y(b) + 12, name([a, b]), 'num', 'start')).join('') + eye(X(0), Y(0))
    + text(X(13) - 4, Y(20.5) + 3, 'hidden', 'num', 'end') + text(188, 168, 'tree', 'num', 'start') + text(250, 168, 'behind', 'num', 'start') + trees.map((t, i) => text(188, 190 + 20 * i, name(t), '', 'start') + text(250, 190 + 20 * i, name(FOUR[i]), '', 'start')).join(''),
    `One of the two nearest hidden squares for k = 2. The other is its mirror picture. The four rings are the hidden trees. A full dot on each line is a tree in front.`];
}
function nine(_, lean) {
  need('nine', lean, SIZE, NEARER, LINE); const [x, y] = NEAREST[3], trees = square(NEAREST[3], 3), W = 62, H = 38, X = (i) => 104 + (W + 4) * i, Y = (j) => 106 - (H + 4) * j; if (!trees.every(hiddenTree)) refuse('nine')('all nine trees must be hidden');
  return [320, 172, `A square of nine trees with the first corner ${name(NEAREST[3])}. Each cell shows a number above 1 that divides both numbers of its tree.`, trees.map((t) => `<rect class="in" x="${X(t[0] - x)}" y="${Y(t[1] - y)}" width="${W}" height="${H}" rx="4"/>` + text(X(t[0] - x) + W / 2, Y(t[1] - y) + H / 2 + 5, String(gcd(...t)), 'num')).join('') + upTo(3).map((i) => text(X(i) + W / 2, 164, String(x + i)) + text(94, Y(i) + H / 2 + 5, String(y + i), '', 'end')).join('') + text(36, 14, 'y', 'num') + text(36, 164, 'x', 'num'),
    `The nearest hidden square for k = 3, at ${name(NEAREST[3])}. Its mirror picture is as near. Each cell shows a number that divides x and y. Dividing by it gives a nearer tree. We found this by computer, and have not proved it in Lean.`];
}
export const trees = Object.fromEntries(Object.entries({ sizes, orchard, places, nearer, crossways, foursights, nine }).map(([k, draw]) => [k, { needs: [], draw }]));
