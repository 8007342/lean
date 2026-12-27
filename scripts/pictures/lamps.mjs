// Pictures for the cards about Lights Out (openspec/changes/human-proof-cards/design.md, section 4). The rules are those of
// ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// The patterns are read from the Lean on the card or from Defs/LightsOut.lean, and positions are played with its rule for one press.
// Each type gives [width, height, text alternative, drawing, caption]. A lamp of a board is [row, column], counted from 0.
import { and, refuse, text, upTo } from './base.mjs';
import { need } from './spin.mjs';
import { read } from '../site-lib.mjs';

const PRESS = 'fun w => if w = v ∨ G.Adj v w then !b w else b w', PLAY = 'l.foldl (press G) b', CAN = '∃ l : List V, play G b l = fun _ => false', EVEN = 'Even (Q.filter fun p => b p = true).card';
const BOARD = 'Adj p q := (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨ (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))', DRAWN = 'Finset.univ.filter fun p => (rows.getD p.1 []).getD p.2 0 = 1';
const ALL = '(∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], CanSwitchOff G fun _ => true)', THREE = '(∀ b, CanSwitchOff (board 3) b)', RULE = (n) => `(∀ b, CanSwitchOff (board ${n}) b ↔ ∀ Q ∈ patterns${n}, EvenIn b Q)`, COUNT = (n, k) => `Nat.card {b // CanSwitchOff (board ${n}) b} = ${k}`;
const same = ([a, b], [c, d]) => a === c && b === d, name = ([r, c]) => `(${r}, ${c})`, f1 = (x) => String(Math.round(x * 10) / 10);
export const has = (P, p) => P.some((x) => same(x, p)), places = (n) => upTo(n).flatMap((r) => upTo(n).map((c) => [r, c]));
/** The definitions of Defs/LightsOut.lean for the boards. A position is the list of its lit lamps. */
export const near = (p, q) => Math.abs(p[0] - q[0]) + Math.abs(p[1] - q[1]) <= 1;
export const press = (n, b, v) => places(n).filter((w) => has(b, w) !== near(v, w));
export const play = (n, b, l) => l.reduce((at, v) => press(n, at, v), b);
export const litIn = (b, q) => b.filter((p) => has(q, p)).length;
/** The patterns that are drawn in a piece of Lean with 0 and 1. */
export function patterns(n, lean = read('lean/LeanBoard/Defs/LightsOut.lean')) {
  const at = lean.indexOf(`def patterns${n}`), part = lean.slice(Math.max(at, 0)).split('\n\n')[0];
  return [...part.matchAll(new RegExp(`drawn ${n} (\\[\\[[\\d,\\s\\[\\]]*?\\]\\])`, 'g'))].map((m) => JSON.parse(m[1])).map((rows) => { if (rows.length !== n || rows.some((r) => r.length !== n)) refuse('lampsets')('a drawing has another size'); return places(n).filter(([r, c]) => rows[r][c] === 1); });
}
export const even = (b, Q) => Q.every((q) => litIn(b, q) % 2 === 0);
/** The shortest list of presses that switches a position off, or null. The presses in the first row decide all others. */
export function solve(n, b) {
  let best = null;
  for (const mask of upTo(2 ** n)) { const first = upTo(n).filter((c) => (mask >> c) & 1).map((c) => [0, c]), l = [...first]; let at = play(n, b, first); for (const [r, c] of places(n)) if (r && has(at, [r - 1, c])) { at = press(n, at, [r, c]); l.push([r, c]); } if (!at.length && (!best || l.length < best.length)) best = l; }
  return best;
}
/** A graph that is not a board: the places of its lamps in the picture, and its lines. */
export const GRAPH = { at: [[34, 40], [112, 24], [186, 54], [132, 116], [44, 110], [284, 34], [268, 114]], edges: [[0, 1], [1, 2], [2, 3], [3, 4], [4, 0], [1, 3], [2, 5], [2, 6]] };
export const changes = (v) => upTo(GRAPH.at.length).filter((w) => w === v || GRAPH.edges.some(([a, b]) => (a === v && b === w) || (a === w && b === v)));
export const times = (l) => upTo(GRAPH.at.length).map((w) => l.filter((v) => changes(v).includes(w)).length);
export const allOut = () => upTo(2 ** GRAPH.at.length).map((m) => upTo(GRAPH.at.length).filter((i) => (m >> i) & 1)).filter((l) => times(l).every((k) => k % 2 === 1)).sort((a, b) => a.length - b.length)[0];

const rays = (x, y, w) => `<path class="line" d="${upTo(8).map((i) => { const a = (i * Math.PI) / 4, c = Math.cos(a) * w, s = Math.sin(a) * w; return `M${f1(x + c * 0.34)} ${f1(y + s * 0.34)}L${f1(x + c * 0.45)} ${f1(y + s * 0.45)}`; }).join('')}"/>`;
const lamp = (x, y, w, on) => (on ? rays(x, y, w) : '') + `<circle class="${on ? 'hit' : 'off'}" cx="${f1(x)}" cy="${f1(y)}" r="${f1(w * 0.26)}"/>`;
/** A board with its corner at (x, y) and w for each lamp. */
const board = (n, x, y, w) => { const at = ([r, c]) => [x + w * (c + 0.5), y + w * (r + 0.5)]; return { at, lamps: (b) => places(n).map((p) => lamp(...at(p), w, has(b, p))).join(''), frame: (l) => l.map(([r, c]) => `<rect class="line thick" x="${f1(x + w * c + 1)}" y="${f1(y + w * r + 1)}" width="${f1(w - 2)}" height="${f1(w - 2)}" rx="4"/>`).join(''),
  area: (q) => q.map(([r, c]) => `<rect class="in" x="${f1(x + w * c)}" y="${f1(y + w * r)}" width="${f1(w)}" height="${f1(w)}"/>`).join(''), grid: `<path class="off" d="${upTo(n + 1).map((i) => `M${f1(x)} ${f1(y + i * w)}h${f1(n * w)}M${f1(x + i * w)} ${f1(y)}v${f1(n * w)}`).join('')}"/>` }; };
const lit = (n) => `${n} ${n === 1 ? 'lamp is' : 'lamps are'} lit`, joined = (at, cut) => `<path class="line" d="${GRAPH.edges.map(([a, b]) => { const [[x, y], [X, Y]] = [at[a], at[b]], l = Math.hypot(X - x, Y - y), c = ((X - x) * cut) / l, d = ((Y - y) * cut) / l; return `M${f1(x + c)} ${f1(y + d)}L${f1(X - c)} ${f1(Y - d)}`; }).join('')}"/>`;

function lamppress(_, lean) {
  need('lamppress', lean, PRESS); const { at } = GRAPH, v = 1, before = [0, 2, 5], hit = changes(v), after = upTo(at.length).filter((i) => before.includes(i) !== hit.includes(i));
  const sheet = (b, title, down) => { const P = at.map(([x, y]) => [x, y + down]); return text(4, down - 2, title, 'num', 'start') + joined(P, 20) + P.map(([x, y], i) => lamp(x, y, 40, b.includes(i))).join('') + `<rect class="line thick" x="${P[v][0] - 20}" y="${P[v][1] - 20}" width="40" height="40" rx="6"/>`; };
  return [320, 304, `Seven lamps, some of them joined by lines, before and after one press. Before it ${lit(before.length)}. The lamp in the frame is dark, and ${hit.length - 1} lamps are joined to it. After the press ${lit(after.length)}.`, sheet(before, 'before', 16) + sheet(after, 'after', 168),
    `One press on the lamp v in the frame. The lamp itself changes, and so do its ${hit.length - 1} neighbours, which are joined to it by lines. The other ${at.length - hit.length} lamps stay as they are.`];
}
const strip = (n, start, l, w, first) => { let b = start; return [null, ...l].map((v, i) => { if (v) b = press(n, b, v); const g = board(n, 6, 22, w); return [`${v ? `Press ${i}, on the lamp ${name(v)}` : first}. ${lit(b.length)}.`, text(6, 14, v ? `press ${i}` : 'start', 'num', 'start') + g.lamps(b) + (v ? g.frame([v]) : '')]; }); };
function lamplist(_, lean) {
  need('lamplist', lean, PLAY); const l = [[1, 1], [0, 2], [1, 1]], S = strip(3, [[0, 0]], l, 34, 'The start');
  return [114, 128, 'Four boards with 3 rows, one after the other: the start and three presses.', S, `A list with ${l.length} presses, from left to right: ${and(l.map(name))}. The frame shows the lamp that was just pressed. The lamp ${name(l[0])} is in the list twice.`];
}
function lampoff(_, lean) {
  need('lampoff', lean, CAN); const start = [[0, 0], [0, 1], [2, 2]], l = solve(3, start), S = l && strip(3, start, l, 34, 'The start'); if (!l || play(3, start, l).length) refuse('lampoff')('no lamp may be lit in the end');
  return [114, 128, `A position on the board with 3 rows, and then ${l.length} presses. In the end no lamp is lit.`, S, `One position with 3 lit lamps. After a list of ${l.length} presses no lamp is lit. So this position can be switched off.`];
}
function lampboard(_, lean) {
  need('lampboard', lean, BOARD); const P = [[0, 0], [0, 2], [2, 2]], k = P.map((p) => places(5).filter((q) => near(p, q)).length - 1);
  return [320, 126, `Three boards with 5 rows of 5 lamps. ${P.map((p, i) => `The lamp ${name(p)} has ${k[i]} neighbours`).join('. ')}.`, P.map((p, i) => { const g = board(5, 6 + 106 * i, 24, 19); return text(53.5 + 106 * i, 14, `${k[i]} neighbours`, 'num') + places(5).map((q) => { const [x, y] = g.at(q), on = near(p, q) && !same(p, q); return `<circle class="${on ? 'hit' : 'off'}" cx="${f1(x)}" cy="${f1(y)}" r="6"/>`; }).join('') + g.frame([p]); }).join(''),
    `The board with n = 5. The neighbours of the lamp in the frame are yellow. In the corner there are ${k[0]}, at the edge ${k[1]}, and further inside ${k[2]}.`];
}
function lampdrawn(_, lean) {
  need('lampdrawn', lean, DRAWN); const q = patterns(4)[0], a = board(4, 14, 24, 32), b = board(4, 178, 24, 32), digits = places(4).map((p) => { const [x, y] = a.at(p); return text(x, y + 5, has(q, p) ? '1' : '0', 'num'); }).join('');
  return [320, 158, `Left, four rows of the digits 0 and 1. Right, the board with 4 rows. The lamps ${and(q.map(name))} are shaded.`, text(78, 15, 'rows', 'num') + digits + text(242, 15, 'the set', 'num') + b.area(q) + b.grid, `An example with n = 4. The digits on the left give the set on the right: ${q.length} lamps, one for each digit 1.`];
}
function lampsets(p, lean) {
  const n = +p.show, Q = patterns(n, lean); if (Q.length !== { 4: 4, 5: 2 }[n]) refuse('lampsets')(`“def patterns${n}” with its drawings is not in this Lean`);
  if (!Q.every((q) => !play(n, [], q).length)) refuse('lampsets')('a set must change nothing'); const w = n === 4 ? 18 : 26, step = n === 4 ? 80 : 158;
  return [320, n * w + 32, `${Q.length} boards with ${n} rows. On each one a set is shaded: ${Q.map((q) => `${q.length} lamps`).join(', ')}.`, Q.map((q, i) => { const g = board(n, (n === 4 ? 4 : 16) + step * i, 22, w); return text((n === 4 ? 4 : 16) + step * i + (n * w) / 2, 14, `${q.length} lamps`, 'num') + g.area(q) + g.grid; }).join(''),
    `The ${Q.length} sets, drawn from the digits in the Lean. If one presses all lamps of one set, then nothing has changed in the end. We checked this for each of them.`];
}
function lampeven(_, lean) {
  need('lampeven', lean, EVEN); const q = patterns(4)[0], b = [[0, 1], [1, 2], [2, 3], [3, 0], [2, 0]], c = b.slice(0, 4), k = [b, c].map((x) => litIn(x, q));
  return [320, 156, `The same set of 8 lamps on two boards with 4 rows. On the left ${k[0]} lit lamps are in the set, on the right ${k[1]}.`, [b, c].map((x, i) => { const g = board(4, 24 + 158 * i, 8, 29); return g.area(q) + g.grid + g.lamps(x) + text(82 + 158 * i, 145, `${k[i]} in Q: ${k[i] % 2 ? 'odd' : 'even'}`, 'num'); }).join(''),
    `The set Q is shaded, and lit lamps are yellow with rays. Count the lit lamps in the shaded part. On the left there are ${k[0]}, and on the right ${k[1]}. Lit lamps outside Q do not count.`];
}
function lampall(_, lean) {
  need('lampall', lean, ALL); const l = allOut(), t = times(l), { at } = GRAPH;
  return [320, 144, `Seven lamps, joined by ${GRAPH.edges.length} lines. ${l.length} lamps have a frame: they are pressed. The numbers in the lamps are ${and(t)}.`, joined(at, 19) + at.map(([x, y], i) => `<circle class="hit" cx="${x}" cy="${y}" r="14"/>${text(x, y + 5, String(t[i]), 'num')}${l.includes(i) ? `<rect class="line thick" x="${x - 19}" y="${y - 19}" width="38" height="38" rx="6"/>` : ''}`).join(''),
    `One example: seven lamps, all lit at the start. Press the ${l.length} lamps in frames. The number says how often a lamp changes. It is always odd, so here all lamps go out.`];
}
function lampthree(_, lean) {
  need('lampthree', lean, THREE); const S = [[[0, 1]], [[0, 0], [1, 1], [2, 1]], places(3)], L = S.map((b) => solve(3, b)); if (L.some((l) => !l)) refuse('lampthree')('all three must have a solution');
  return [320, 128, `Three positions on the board with 3 rows, with ${and(S.map((b) => b.length))} lit lamps. Frames mark the lamps to press: ${and(L.map((l) => l.length))} of them.`, S.map((b, i) => { const g = board(3, 8 + 106 * i, 8, 31); return g.lamps(b) + g.frame(L[i]) + text(54 + 106 * i, 119, `${L[i].length} presses`, 'num'); }).join(''),
    `Three of the ${2 ** 9} positions. Press the lamps in frames, and all lamps go out. The claim says that this is possible for every position.`];
}
/** A position that can be switched off, and one that differs in a single lamp and cannot. */
export const PAIRS = { 4: [play(4, [], [[1, 1], [2, 3]]), [0, 0]], 5: [play(5, [], [[1, 1], [3, 4], [0, 3]]), [0, 1]] };
function lamprule(p, lean) {
  const n = +p.show, Q = patterns(n); need('lamprule', lean, RULE(n)); const [good, other] = PAIRS[n], bad = places(n).filter((x) => has(good, x) !== same(x, other)); if (!solve(n, good) || solve(n, bad)) refuse('lamprule')('the first must be possible and the second not');
  const w = n === 4 ? 17 : 24, step = n === 4 ? 79 : 156, left = n === 4 ? 5 : 22, high = n * w + 48, K = [good, bad].map((b) => Q.map((q) => litIn(b, q)));
  return [320, 2 * high, `Two positions on the board with ${n} rows, each drawn ${Q.length} times, once for each set. In the first one the sets have ${and(K[0])} lit lamps, in the second one ${and(K[1])}.`, [good, bad].map((b, j) => text(4, high * j + 14, j ? `the same, but ${name(other)} has changed` : 'a position', 'num', 'start') + Q.map((q, i) => { const g = board(n, left + step * i, high * j + 22, w); return g.area(q) + g.lamps(b) + text(left + step * i + (n * w) / 2, high * j + n * w + 38, `${K[j][i]}, ${K[j][i] % 2 ? 'odd' : 'even'}`, 'num'); }).join('')).join(''),
    `Two positions, each drawn once for each set. The numbers count the lit lamps in the shaded part. Above, all are even. Below, one lamp has changed, and not all are even. So the claim says: only the upper one can be switched off.`];
}
function lampcount(_, lean) {
  need('lampcount', lean, COUNT(4, 4096), COUNT(5, 8388608)); const parts = [[4, 4096], [5, 8388608]].map(([n, k]) => [n, k, 2 ** (n * n) / k]), num = (x) => x.toLocaleString('en-US');
  return [320, 108, parts.map(([n, k, m]) => `${n} rows: ${num(k)} of ${num(2 ** (n * n))} positions, one in ${m}`).join('. ') + '.', parts.map(([n, , m], i) => text(8 + 160 * i, 16, `${n} rows: 1 in ${m}`, 'num', 'start') + upTo(m).map((j) => `<rect class="${j ? 'off' : 'hit'}" x="${8 + 160 * i + 18 * (j % 4)}" y="${26 + 18 * (j >> 2)}" width="16" height="16"/>`).join('')).join(''),
    parts.map(([n, k, m]) => `On ${n} rows there are ${num(2 ** (n * n))} positions, and ${num(k)} is one in ${m}.`).join(' ')];
}
const show = { lampsets: ['4', '5'], lamprule: ['4', '5'] };
export const lamps = Object.fromEntries(Object.entries({ lamppress, lamplist, lampoff, lampboard, lampdrawn, lampsets, lampeven, lampall, lampthree, lamprule, lampcount }).map(([k, draw]) => [k, { needs: show[k] ? ['show'] : [], ...(show[k] ? { shows: show[k] } : {}), draw }]));
