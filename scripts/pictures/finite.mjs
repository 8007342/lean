// More pictures for the cards of Human Needed: lists and sums of numbers, subsets, points in the plane, characters, remainders, and the
// regions of zeta. ../human-pictures.mjs takes them in. The rules are the same: the data names a few starting numbers, all others are
// computed here or read from the Lean of the card, and a picture about another Lean is refused. A type gives [width, height, label, body, caption].
import { esc } from '../site-lib.mjs';
import { and, upTo } from './base.mjs';

const text = (x, y, s, cls = '', anchor = 'middle') => `<text x="${+(+x).toFixed(1)}" y="${+(+y).toFixed(1)}" text-anchor="${anchor}"${cls ? ` class="${cls}"` : ''}>${esc(String(s))}</text>`;
const left = (x, y, s, cls) => text(x, y, s, cls, 'start');
const cell = (x, y, w, h, s, cls) => `<rect class="${cls}" x="${+x.toFixed(1)}" y="${y}" width="${w}" height="${h}" rx="4"/>${s === '' ? '' : text(x + w / 2, y + h / 2 + 5, s, 'num')}`;
const path = (cls, d) => `<path class="${cls}" d="${d}"/>`;
const low = (n) => String(n).replace(/\d/g, (d) => '₀₁₂₃₄₅₆₇₈₉'[d]), high = (n) => String(n).replace(/\d/g, (d) => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
const dec = (v, n = 3) => v.toFixed(n).replace('-', '−');
const digits = (v) => { const n = Math.max(3, 2 - Math.floor(Math.log10(v))); return v.toFixed(n); }; // three digits that say something, never 1e-7
const gcd = (a, b) => (b ? gcd(b, a % b) : a), lcm = (a, b) => (a / gcd(a, b)) * b;
const isPrime = (m) => { if (m < 2) return false; for (let d = 2; d * d <= m; d++) if (m % d === 0) return false; return true; };
const whole = (m, least = 0) => Number.isInteger(m) && m >= least;
const power = (x, n, p) => { let r = 1; for (let i = 0; i < n; i++) r = (r * x) % p; return r; };
/** A refusal that names the picture, and one that wants words in the Lean. */
const says = (type) => (why) => { throw new Error(`the picture “${type}”: ${why}`); };
const needs = (lean, no, ...pieces) => { for (const s of pieces) if (!lean.replace(/\s+/g, ' ').includes(s)) no(`“${s}” is not in this Lean`); };

// ---- what is computed ----------------------------------------------------------------------------------
/** The first positive numbers that no prime in `without` divides: all their prime factors lie in P, the set of all other primes. */
export const smooth = (without, count) => { const out = []; for (let m = 1; out.length < count; m++) if (without.every((p) => m % p)) out.push(m); return out; };
/** L₀, L₁, …: the least common multiple of the first n of these numbers, for n = 0 … count - 1. */
export const lcms = (list, count) => upTo(count).map((n) => list.slice(0, n).reduce(lcm, 1));
/** The subsets of 0 … n - 1 with k elements. */
export const subsetsOf = (n, k, from = 0) => (k === 0 ? [[]] : upTo(n).filter((a) => a >= from).flatMap((a) => subsetsOf(n, k - 1, a + 1).map((s) => [a, ...s])));
const shared = (s, t) => s.filter((a) => t.includes(a));
export const joined = (s, t, k) => shared(s, t).length + 1 === k;
/** A colouring of J(n, k) with the fewest colours, as a list of colour classes. Every smaller number of colours is tried and fails. */
export function colouring(n, k) {
  const all = subsetsOf(n, k), next = all.map((s) => all.map((t, j) => (joined(s, t, k) ? j : -1)).filter((j) => j >= 0));
  for (let c = 1; ; c++) {
    const col = all.map(() => -1);
    const go = (used, left) => {
      if (!left) return true;
      let at = -1, most = -1; // the vertex that sees the most colours comes first
      col.forEach((x, i) => { if (x < 0) { const seen = new Set(next[i].map((j) => col[j]).filter((y) => y >= 0)).size; if (seen > most) [at, most] = [i, seen]; } });
      for (let x = 0; x < Math.min(c, used + 1); x++) if (next[at].every((j) => col[j] !== x)) { col[at] = x; if (go(Math.max(used, x + 1), left - 1)) return true; }
      col[at] = -1; return false;
    };
    if (go(0, all.length)) return upTo(c).map((x) => all.filter((_, i) => col[i] === x));
  }
}
const H = Math.sqrt(3) / 2;
/** Points in the plane, by the name in the data. */
export const SHAPES = {
  pair: [[0, 0], [1, 0]], triangle: [[0, 0], [1, 0], [0.5, H]], square: [[0, 0], [1, 0], [1, 1], [0, 1]], row: [[0, 0], [1, 0], [2, 0], [3, 0]], rhombus: [[0, 0], [1, 0], [0.5, H], [1.5, H]],
  flat: [[0, 0], [12 / 13, 5 / 13], [24 / 13, 0], [12 / 13, -5 / 13]], hexagon: [[0, 0], ...upTo(6).map((i) => [Math.cos((i * Math.PI) / 3), Math.sin((i * Math.PI) / 3)])],
};
/** All pairs of different points with their distance; a distance is 1 if only rounding keeps it from 1. */
export const pairs = (pts) => pts.flatMap((a, i) => pts.slice(i + 1).map((b, j) => { const d = Math.hypot(a[0] - b[0], a[1] - b[1]); return { i, j: i + 1 + j, d: Math.abs(d - 1) < 1e-9 ? 1 : d }; }));
const ones = (pts) => pairs(pts).filter((p) => p.d === 1).length, least = (pts) => Math.min(...pairs(pts).map((p) => p.d));
/** A character modulo a prime q, as [real, imaginary] at 0 … q - 1. Of order 2 (values 1, −1) or 4 (values 1, i, −1, −i), so primitive. */
export function character(q, order) {
  const g = upTo(q).find((a) => a && new Set(upTo(q - 1).map((e) => power(a, e, q))).size === q - 1), out = upTo(q).map(() => [0, 0]);
  for (let e = 0; e < q - 1; e++) out[power(g, e, q)] = [[1, 0], [0, 1], [-1, 0], [0, -1]][((e % order) * 4) / order];
  return out;
}
const value = ([a, b]) => (b ? (b > 0 ? 'i' : '−i') : String(a).replace('-', '−'));
const plus = (list) => list.reduce(([a, b], [c, d]) => [a + c, b + d], [0, 0]), size = ([a, b]) => Math.hypot(a, b);
/** The largest absolute value of a sum over any stretch. A full period adds up to 0, so stretches within two periods are enough. */
export function largest(q, order = 2) {
  const c = character(q, order), sums = [[0, 0]];
  for (let n = 0; n < 2 * q; n++) sums.push(plus([sums.at(-1), c[n % q]]));
  return Math.max(...sums.flatMap((a, i) => sums.slice(i).map((b) => Math.hypot(b[0] - a[0], b[1] - a[1]))));
}
/** Whether xⁿ + yⁿ = zⁿ has a solution modulo p with none of the three 0. */
export function solvable(n, p) { const all = new Set(upTo(p - 1).map((x) => power(x + 1, n, p))); return [...all].some((a) => [...all].some((b) => all.has((a + b) % p))); }
/** How far the edge lies to the left of 1 at height t. */
export const reach = (c, t, pow) => c / Math.log(t) ** pow;

// ---- what is drawn -------------------------------------------------------------------------------------
const NEEDS = { smooth: ['without', 'show'], subsets: ['n', 'k'], colours: ['k'], beyond: ['is', 'to'], plane: ['show', 'sets'], ruler: ['to'], character: ['show'], remainders: ['show'], region: ['show'] };
const frac = (x, y, a, b) => text(x, y - 6, a, 'num') + path('line', `M${x - 15} ${y} H${x + 15}`) + text(x, y + 16, b, 'num');
const set = (s) => `{${s.join(', ')}}`;
const TYPES = {
  // The set P is all primes but a few. Which numbers have only primes of P in them; their list; the least common multiple; the sum.
  smooth({ without, show, n }, lean) {
    const no = says('smooth');
    if (!Array.isArray(without) || !without.length || !without.every(isPrime)) no('"without" must be a list of primes, those that are not in P');
    const P = `Here P is every prime except ${and(without)}.`;
    if (show === 'numbers' || show === 'list') {
      const list = show === 'list'; needs(lean, no, list ? 'Nat.nth' : 'p ∣ n → p ∈ P');
      const good = (m) => m > 0 && without.every((p) => m % p), w = 35, h = list ? 58 : 42, x = (m) => 2 + (m % 8) * 40, y = (m) => 4 + Math.floor(m / 8) * h, all = upTo(16), kept = all.filter(good);
      const body = all.map((m) => cell(x(m), y(m), w, 34, m, good(m) ? 'in' : 'out') + (list && good(m) ? text(x(m) + w / 2, y(m) + 49, `a${low(kept.indexOf(m))}`) : '')).join('');
      return [320, 2 * h + 4, `Of the numbers 0 to 15, those on the list are ${and(kept)}.`, body, list
        ? `${P} The full boxes are the numbers on the list, and below each stands its name. ${kept.slice(0, 3).map((m, i) => `a${low(i)} = ${m}`).join(', ')}, and so on without end.`
        : `${P} The full boxes are the numbers on the list. 1 is one of them. ${and(all.filter((m) => m && !good(m)))} ${all.filter((m) => m && !good(m)).length > 1 ? 'are' : 'is'} not, because of ${and(without, 'or')}. 0 is not, because it is not positive.`];
    }
    if (show === 'lcm') {
      needs(lean, no, '(Finset.range n).lcm (a P)');
      if (!whole(n, 1) || n > 5) no('"n" must be a whole number from 1 to 5');
      const list = smooth(without, n + 1), w = 44, x = (i) => 4 + i * 52 + (i === n ? 8 : 0), L = lcms(list, n + 1)[n];
      return [320, 108, `The first ${n} numbers are ${and(list.slice(0, n))}. Their least common multiple is ${L}.`, list.map((a, i) => cell(x(i), 4, w, 36, a, i < n ? 'in' : 'out') + text(x(i) + w / 2, 57, `a${low(i)}`)).join('')
        + path('line', `M4 66 V72 H${x(n - 1) + w} V66`) + left(4, 96, `least common multiple: ${L}`, 'num'), `${P} For n = ${n} the first ${n} numbers count, from a₀ to a${low(n - 1)}. The next one, a${low(n)} = ${list[n]}, does not. The smallest number that all ${n} divide is ${L}.`];
    }
    if (show !== 'sum' && show !== 'extra') no(`"show" is ${show}, not numbers, list, lcm, sum or extra`);
    needs(lean, no, "∑' n, (1 : ℝ) / (partialLcm P n)");
    const L = lcms(smooth(without, 5), 5), extra = show === 'extra', x = (i) => 30 + i * 59;
    const body = L.map((b, i) => `<rect class="${extra && !i ? 'hit' : 'in'}" x="${x(i) - 22}" y="22" width="44" height="50" rx="4"/>${frac(x(i), 47, 1, b)}${text(x(i), 14, `n = ${i}`)}${text(x(i) + 30, 52, '+')}`).join('') + left(x(4) + 38, 52, '…')
      + (extra ? left(2, 92, 'Lean only') + path('line', `M${x(1) - 22} 78 V84 H314`) + text((x(1) + 300) / 2, 100, 'the sum of the problem') : '');
    return [320, extra ? 108 : 78, `The sum begins ${L.map((b) => `1/${b}`).join(' + ')}.`, body, extra
      ? `${P} The boxes with n = 1, 2, 3, … are the terms of the problem. Lean’s sum has the box with n = 0 as well, and that term is 1/${L[0]} = 1.`
      : `${P} Each term is 1 divided by a least common multiple. For n = 4 that is the one of the first 4 numbers on the list, ${L[4]}.`];
  },
  // The Johnson graph: which sets are its points, which two are joined, and what the two numbers in its name are.
  subsets({ n, k, sets, pairs: two }, lean) {
    const no = says('subsets'), fits = (s) => Array.isArray(s) && new Set(s).size === s.length && s.every((a) => whole(a) && a < n);
    if (!whole(n, 1) || n > 7 || !whole(k, 1) || k > n) no('"n" must be a whole number from 1 to 7, and "k" one from 1 to n');
    const w = 26, x = (a) => 24 + a * 29, right = x(n) + 6, row = (s, y, cls) => upTo(n).map((a) => cell(x(a), y, w, 24, a, s.includes(a) ? cls(a) : 'out')).join('');
    if (sets) {
      needs(lean, no, 'Finset (Fin n) // #s = k');
      if (!sets.length || !sets.every(fits)) no(`"sets" must hold sets of different numbers below ${n}`);
      const verdict = (s) => (s.length === k ? 'a vertex' : 'not a vertex');
      return [320, sets.length * 34, sets.map((s) => `${set(s)} has ${s.length} elements and is ${verdict(s)}.`).join(' '), sets.map((s, i) => row(s, 4 + i * 34, () => 'in') + left(right, 21 + i * 34, `${s.length}: ${verdict(s)}`)).join(''),
        `n = ${n}, k = ${k}. The things are ${and(upTo(n))}. Each row is one set of them, with full boxes for what is in it. A set is a vertex if it has exactly ${k} elements.`];
    }
    if (two) {
      needs(lean, no, '#(s.val ∩ t.val) + 1 = k');
      if (!two.length || !two.every((p) => p.length === 2 && p.every((s) => fits(s) && s.length === k))) no(`"pairs" must hold pairs of sets with ${k} different numbers below ${n}`);
      const h = 68, said = ([s, t]) => `${shared(s, t).length} in common`, verdict = ([s, t]) => (joined(s, t, k) ? 'joined' : 'not joined');
      return [320, two.length * h - 8, two.map((p) => `${set(p[0])} and ${set(p[1])}: ${said(p)}, ${verdict(p)}.`).join(' '), two.map((p, i) => p.map((s, j) => text(10, 21 + i * h + j * 28, j ? 't' : 's', 'num') + row(s, 4 + i * h + j * 28, (a) => (shared(...p).includes(a) ? 'hit' : 'in'))).join('')
        + left(right, 21 + i * h, said(p)) + left(right, 49 + i * h, verdict(p), 'num')).join(''), `n = ${n}, k = ${k}. Each picture shows two sets s and t, one above the other. The boxes with a heavier edge are the elements in both. Joined means exactly ${k - 1} in common.`];
    }
    needs(lean, no, '"J(" n ", " k ")" => johnson n k');
    const all = subsetsOf(n, k), cw = 14 + k * 14, per = Math.floor(320 / (cw + 6));
    if (all.length > 21) no(`${all.length} sets are too many to read`);
    return [320, 42 + Math.ceil(all.length / per) * 32, `J(${n}, ${k}) has the ${all.length} sets ${all.map(set).join(', ')}.`, left(4, 24, `J(${n}, ${k})`, 'big') + left(76, 24, `${n} things, ${k} in each set`) + all.map((s, i) => cell(4 + (i % per) * (cw + 6), 38 + Math.floor(i / per) * 32, cw, 27, s.join(' '), 'in')).join(''),
      `In J(${n}, ${k}) the first number, ${n}, says how many things there are: ${and(upTo(n))}. The second one, ${k}, is the size of each set. That gives ${all.length} vertices. J(${k}, ${n}) would have ${subsetsOf(k, n).length || 'none'}.`];
  },
  // J(2k, k) with as few colours as possible: one row for each colour.
  colours({ k }, lean) {
    const no = says('colours'); needs(lean, no, 'J(2 * k, k).chromaticNumber');
    if (k !== 2 && k !== 3) no('"k" must be 2 or 3: larger graphs take too long and do not fit');
    const rows = colouring(2 * k, k), w = 14 + k * 14, all = rows.flat().length;
    return [320, rows.length * 34, `J(${2 * k}, ${k}) with ${rows.length} colours: ${rows.map((r, i) => `colour ${i + 1}: ${r.map(set).join(', ')}`).join('; ')}.`, rows.map((r, i) => left(4, 22 + i * 34, `colour ${i + 1}`) + r.map((s, j) => cell(68 + j * (w + 6), 4 + i * 34, w, 27, s.join(' '), 'in')).join('')).join(''),
      `k = ${k}: the ${all} subsets with ${k} of the things ${and(upTo(2 * k))}. Each row has one colour, and no two sets in a row share exactly ${k - 1}. We tried every way with ${rows.length - 1} colours, and none works. So the number is ${rows.length}.`];
  },
  // Which values pass “> k + 1” or “< 3 * n” at the end of a statement.
  beyond({ is, to }, lean) {
    const no = says('beyond'), m = lean.trim().match(/([<>]) (?:(\d+) \* )?([kn])(?: \+ (\d+))?$/);
    if (!m) no('this Lean does not end in “> k + 1” or “< 3 * n”');
    if (!whole(is, 1) || !whole(to, 1) || to > 15) no('"is" and "to" must be whole numbers, and "to" at most 15');
    const edge = is * Number(m[2] ?? 1) + Number(m[4] ?? 0), up = m[1] === '>', ok = (a) => (up ? a > edge : a < edge), name = `${m[2] ?? ''}${m[3]}${m[4] ? ` + ${m[4]}` : ''}`, all = upTo(to + 1), step = 290 / to, at = (a) => 15 + a * step, r = Math.min(8, step * 0.38);
    if (edge >= to || edge < 1) no(`${name} is ${edge}, and the line must go beyond it`);
    return [320, 88, `Of 0 to ${to}, those that pass are ${and(all.filter(ok))}. ${edge} does not.`, text(at(edge), 16, `${name} = ${edge}`, 'num') + path('line', `M${at(edge).toFixed(1)} 22 V38`) + all.map((a) => path('line', `M${(at(a) + r).toFixed(1)} 48 H${a === to ? 318 : (at(a + 1) - r).toFixed(1)}`)
      + (ok(a) ? `<g class="dot"><circle cx="${at(a).toFixed(1)}" cy="48" r="${r.toFixed(1)}"/></g>` : `<circle class="out" cx="${at(a).toFixed(1)}" cy="48" r="${r.toFixed(1)}"/>`) + text(at(a), 76, a, ok(a) ? 'num' : '')).join(''),
      `For ${m[3]} = ${is}, ${name} is ${edge}. The claim says that the value is one of the full dots. ${edge} itself has an empty dot.${up ? ' The line goes on to the right without end.' : ''}`];
  },
  // Small sets of points, side by side: thin lines are at distance 1, dashed ones longer, thick ones shorter.
  plane({ show, sets, n }, lean) {
    const no = says('plane'), known = { pairs: ['s.sym2'], unit: ['s.sym2', '= 1'], apart: ['s.Pairwise (ε ≤ edist · ·)'], allowed: ['s.card = n', "IsSeparated' 1"], most: ['⨆', 'unitDistNum s'], below: ['f 2 n < 3 * n'] };
    if (!known[show]) no(`"show" is ${show}, not one of ${Object.keys(known).join(', ')}`);
    needs(lean, no, ...known[show]);
    if (!Array.isArray(sets) || !sets.length || sets.length > 3) no('"sets" must hold one to three names');
    for (const s of sets) if (!SHAPES[s]) no(`there are no points “${s}”, only ${Object.keys(SHAPES).join(', ')}`);
    const all = sets.map((s) => SHAPES[s]), each = 320 / all.length, wide = Math.max(...all.map((p) => Math.max(...p.map((a) => a[0])) - Math.min(...p.map((a) => a[0])))), tall = Math.max(...all.map((p) => Math.max(...p.map((a) => a[1])) - Math.min(...p.map((a) => a[1]))));
    const unit = Math.min(80, (each - 28) / wide, 150 / tall), h = tall * unit + 24, cls = (d) => (d === 1 ? 'line' : d > 1 ? 'line dash' : 'line strong');
    const at = (p) => { const [a, b] = [0, 1].map((c) => [Math.min(...p.map((q) => q[c])), Math.max(...p.map((q) => q[c]))]); return (q, i) => [each * (i + 0.5) + (q[0] - (a[0] + a[1]) / 2) * unit, h / 2 - (q[1] - (b[0] + b[1]) / 2) * unit]; };
    const drawn = all.map((p, i) => { const f = at(p), xy = p.map((q) => f(q, i).map((v) => +v.toFixed(1))); return pairs(p).filter((e) => show !== 'most' || e.d === 1).map((e) => path(cls(e.d), `M${xy[e.i].join(' ')} L${xy[e.j].join(' ')}`)).join('') + xy.map((q, j) => `<g class="dot"><circle cx="${q[0]}" cy="${q[1]}" r="${show === 'pairs' ? 11 : 5}"/></g>${show === 'pairs' ? text(q[0], q[1] - 16, 'ABC'[j], 'num') : ''}`).join(''); }).join('');
    const under = (rows) => rows.map((r, j) => r.map((s, i) => text(each * (i + 0.5), h + 16 + j * 18, s, j ? 'num' : '')).join('')).join('');
    if (show === 'pairs') {
      if (all.length !== 1 || all[0].length !== 3) no('for pairs it needs one set of three points');
      const names = ['AB', 'AC', 'BC', 'AA', 'BB', 'CC'], w = 44;
      return [320, h + 60, 'Six pairs: AB, AC and BC of two points, and AA, BB and CC of one point with itself.', `<g transform="translate(0 19)">${drawn}</g>` + names.map((s, i) => cell(4 + i * 53, h + 22, w, 32, s, i < 3 ? 'in' : 'out')).join(''),
        'Three points A, B and C. Below are the 6 pairs in Lean’s set. BA is the same pair as AB. The dashed ones pair a point with itself, at distance 0, so the test “= 1” drops them.'];
    }
    if (show === 'unit') {
      if (all.length !== 1) no('for unit it needs one set');
      const e = pairs(all[0]), far = [...new Set(e.filter((p) => p.d !== 1).map((p) => dec(p.d)))];
      return [320, h, `${all[0].length} points with ${ones(all[0])} pairs at distance 1, out of ${e.length}.`, drawn, `${all[0].length} points make ${e.length} pairs. The ${ones(all[0])} pairs with a full line are at distance exactly 1, and they count. The ${e.length - ones(all[0])} with a dashed line are at distance ${and(far)}, and they do not.`];
    }
    if (show === 'below') {
      if (all.length !== 1) no('for below it needs one set');
      const [p] = all, c = ones(p); if (least(p) < 1 || !(c < 3 * p.length)) no('these points are too close, or against the theorem');
      return [320, h, `${p.length} points with ${c} ${c === 1 ? 'pair' : 'pairs'} at distance 1.`, drawn, `n = ${p.length} points in the plane. ${c === 1 ? '1 pair, the one with a full line, is' : `${c} pairs, those with a full line, are`} at distance 1. Three times n is ${3 * p.length}, and ${c} is less. This is one example, not the proof.`];
    }
    if (show === 'most') {
      const m = all[0].length; if (all.some((p) => p.length !== m || least(p) < 1)) no('all sets must have the same number of points, and no distance below 1');
      const v = all.map(ones), most = Math.max(...v);
      return [320, h + 24, `Three sets of ${m} points have ${and(v)} pairs at distance 1.`, drawn + under([v.map((c) => `${c} pairs`)]), `Sets of n = ${m} points in the plane, with a line for each pair at distance 1. The largest count among these ${v.length} is ${most}. The supremum looks at every allowed set, not only at these.`];
    }
    const good = (p) => least(p) >= 1 && (show === 'apart' || p.length === n);
    if (show === 'allowed' && !whole(n, 1)) no('it needs "n", the number of points');
    const near = all.map((p) => dec(least(p)).replace(/\.0+$/, ''));
    return [320, h + 42, all.map((p, i) => `${p.length} points, smallest distance ${near[i]}: ${good(p) ? 'allowed' : 'not allowed'}.`).join(' '), drawn + under([all.map((p, i) => (show === 'apart' ? `smallest ${near[i]}` : `${p.length} points, ${near[i]}`)), all.map((p) => (good(p) ? 'allowed' : 'not allowed'))]),
      `${show === 'apart' ? 'Here ε is 1.' : `Here n is ${n}. Below each set stand its number of points and its smallest distance.`} Full lines are at distance exactly 1, which is allowed. Dashed lines are longer.${all.some((p) => least(p) < 1) ? ' The thick line is shorter than 1, and that is not allowed.' : ''}`];
  },
  // The distance between two points, by Pythagoras.
  ruler({ to }, lean) {
    const no = says('ruler'); needs(lean, no, 'EuclideanSpace ℝ (Fin n)');
    if (!Array.isArray(to) || to.length !== 2 || !to.every((a) => whole(a, 1) && a <= 6)) no('"to" must be two whole numbers from 1 to 6');
    const [a, b] = to, u = 30, x = (v) => 60 + v * u, y = (v) => 14 + (b - v) * u, d = Math.hypot(a, b), said = Number.isInteger(d) ? d : dec(d);
    const grid = upTo(a + 1).map((i) => path('off', `M${x(i)} ${y(b)} V${y(0)}`)).join('') + upTo(b + 1).map((j) => path('off', `M${x(0)} ${y(j)} H${x(a)}`)).join('');
    return [320, y(0) + 26, `From (0, 0) to (${a}, ${b}) the distance is ${said}.`, grid + path('line', `M${x(0)} ${y(0)} H${x(a)} V${y(b)}`) + path('line strong', `M${x(0)} ${y(0)} L${x(a)} ${y(b)}`) + [[0, 0], to].map(([p, q]) => `<g class="dot"><circle cx="${x(p)}" cy="${y(q)}" r="5"/></g>`).join('')
      + text(x(a / 2), y(0) + 18, a, 'num') + left(x(a) + 9, y(b / 2) + 5, b, 'num') + text(x(a / 2) - 16, y(b / 2) - 4, said, 'num'), `n = 2: from (0, 0) to (${a}, ${b}). The square root of ${a}² + ${b}² = ${a * a + b * b} is ${said}, the length of the thick line. That is the distance in this space.`];
  },
  // A character modulo a prime: its values, a stretch of them with its sum, and how large such sums become.
  character({ show, q, order = 2, from, to, at }, lean) {
    const no = says('character'), prime = (p) => isPrime(p) && p > 2 && (p - 1) % order === 0;
    if (order !== 2 && order !== 4) no('"order" must be 2 or 4');
    if (show !== 'sizes' && !prime(q)) no(`"q" must be an odd prime, with q − 1 divisible by ${order}`);
    needs(lean, no, 'DirichletCharacter ℂ q');
    const c = show === 'sizes' ? [] : character(q, order), w = 32;
    if (show === 'values') {
      if (q > 7) no('"q" must be at most 7');
      const x = (n) => 34 + n * 41, [a, b] = upTo(q).flatMap((s) => upTo(q).map((t) => [s, t])).find(([s, t]) => s > 1 && t > s && c[s][order === 4 ? 1 : 0] && s * t > q);
      return [320, 92, `The values at 0 to ${q - 1} are ${c.map(value).join(', ')}.`, text(12, 25, 'n') + text(12, 67, 'χ(n)', '', 'start').replace('x="12"', 'x="2"') + c.map((v, n) => text(x(n) + w / 2, 25, n) + cell(x(n), 44, w, 36, value(v), size(v) ? 'in' : 'out')).join(''),
        `One character χ modulo ${q}. It is 0 only at 0, the one remainder that shares a factor with ${q}. For example, ${a} · ${b} = ${a * b} has the remainder ${(a * b) % q}. And χ(${a}) · χ(${b}) = ${value(c[a])} · ${value(c[b])} is χ(${(a * b) % q}) = ${value(c[(a * b) % q])}.`];
    }
    if (show === 'stretch' || show === 'sum') {
      needs(lean, no, '‖∑ n ∈ Finset.Ico M N, χ (n : ZMod q)‖');
      if (!whole(from) || !whole(to) || to <= from) no('it needs "from" and "to", the numbers M < N');
      const first = Math.max(0, from - 1), all = upTo(to - first + 2).map((i) => first + i), W = Math.min(w, Math.floor(320 / all.length) - 5), x = (n) => 3 + (n - first) * (W + 5), got = all.filter((n) => n >= from && n < to), v = got.map((n) => c[n % q]), s = plus(v), sum = show === 'sum';
      if (all.length > 10) no('at most 8 numbers fit');
      if (s[1]) no('take a stretch whose sum is a real number');
      return [320, 98, `The stretch from ${from} to ${to - 1} has the values ${v.map(value).join(', ')}, with the sum ${value(s)}.`, all.map((n) => { const on = got.includes(n); return text(x(n) + W / 2, 46, n, on ? 'num' : '') + cell(x(n), 56, W, 36, value(c[n % q]), on ? 'in' : 'out'); }).join('') + text(x(from) + W / 2, 14, 'M', 'num') + text(x(to) + W / 2, 14, 'N', 'num') + [from, to].map((n) => path('line', `M${(x(n) + W / 2).toFixed(1)} 19 V32`)).join(''),
        sum ? `A character modulo ${q}, with M = ${from} and N = ${to}. The full boxes are added: ${v.map(value).join(' + ').replace(/\+ −/g, '− ')} = ${value(s)}. The absolute value of that is ${size(s)}. Adding the absolute values one by one would give ${v.reduce((a, b) => a + size(b), 0)}.`
          : `M = ${from} and N = ${to}: the full boxes are the numbers that are added, ${and(got)}. ${from} is in, and ${to} is out. In the boxes stand the values of a character modulo ${q}.`];
    }
    needs(lean, no, '≤ C * √q * Real.log q');
    const room = (p) => Math.sqrt(p) * Math.log(p);
    if (show === 'product') {
      const parts = [['C', '1'], ['√q', dec(Math.sqrt(q))], ['log q', dec(Math.log(q))], ['bound', dec(room(q))]], x = (i) => 4 + i * 80;
      return [320, 100, `With C = 1 and q = ${q} the bound is ${dec(room(q))}. The largest sum is ${largest(q, order)}.`, parts.map(([name, v], i) => text(x(i) + 32, 16, name) + cell(x(i), 24, 64, 36, v, i < 3 ? 'in' : 'hit') + (i < 3 ? text(x(i) + 72, 47, i < 2 ? '×' : '≈') : '')).join('') + left(4, 88, `largest sum of our character: ${largest(q, order)}`, 'num'),
        `q = ${q}, with C = 1 as an example. The three numbers on the left, rounded here, are all that the bound is made of. We tried every stretch: for our character no sum has an absolute value above ${largest(q, order)}. This is one q, not the proof.`];
    }
    if (show !== 'sizes') no(`"show" is ${show}, not values, stretch, sum, product or sizes`);
    if (!Array.isArray(at) || at.length < 3 || at.length > 7 || !at.every(prime)) no('"at" must be 3 to 7 odd primes');
    const v = at.map((p) => largest(p, order)), top = Math.max(...at.map(room)), y = (a) => +(124 - (a / top) * 106).toFixed(1), W = 280 / at.length, x = (i) => 30 + (i + 0.5) * W;
    if (at.some((p, i) => v[i] > room(p))) no('with C = 1 one of the sums is too large');
    return [320, 150, `The largest sums are ${at.map((p, i) => `${dec(v[i]).replace(/\.0+$/, '')} for q = ${p}`).join(', ')}.`, at.map((p, i) => `<rect class="in" x="${(x(i) - W * 0.35).toFixed(1)}" y="${y(room(p))}" width="${(W * 0.7).toFixed(1)}" height="${(124 - y(room(p))).toFixed(1)}"/><g class="dot"><circle cx="${x(i).toFixed(1)}" cy="${y(v[i])}" r="5"/></g>${text(x(i), 144, p)}`).join('') + path('line', 'M24 124 H316') + text(12, 144, 'q'),
      `One character for each q. The dot is the largest absolute value of a sum over any stretch. The box is the room for it, C √q log q, with the same C = 1 for every q. C = 1 is an example, and these are a few q, not the proof.`];
  },
  // Remainders: adding them, leaving out 0, one solution of Fermat's equation, and the primes that have one.
  remainders({ show, p, n, x, y, z, exponents, to }, lean) {
    const no = says('remainders'), box = 312;
    needs(lean, no, 'x ^ n + y ^ n = z ^ n', 'ZMod p');
    if (show === 'primes') {
      if (!Array.isArray(exponents) || !exponents.length || exponents.length > 4 || !exponents.every((e) => whole(e, 1) && e < 10)) no('"exponents" must hold one to four numbers from 1 to 9');
      const ps = upTo((to ?? 0) + 1).filter(isPrime), w = Math.floor(box / ps.length) - 3, bad = exponents.map((e) => ps.filter((q) => !solvable(e, q)));
      if (ps.length < 3 || ps.length > 13) no('"to" must leave 3 to 13 primes');
      if (bad.some((b) => b.at(-1) === ps.at(-1) || !b.length)) no('a row must begin with primes without a solution, and end with one that has a solution');
      const h = 54, body = exponents.map((e, i) => left(4, 14 + i * h, `exponent ${e}`, 'num') + ps.map((q, j) => cell(4 + j * (w + 3), 20 + i * h, w, 26, q, bad[i].includes(q) ? 'out' : 'in')).join('')).join('');
      const rows = exponents.map((e, i) => `Exponent ${e}: ${and(bad[i])} ${bad[i].length > 1 ? 'have' : 'has'} none.`).join(' ');
      return [320, exponents.length * h - 4, `The primes up to ${ps.at(-1)}. ${rows}`, body, `Every prime up to ${ps.at(-1)}. A full box has a solution with none of x, y, z equal to 0, a dashed one has none. ${rows} ${exponents.length > 1 ? 'The last prime without one depends on the exponent.' : `Up to ${ps.at(-1)}, N = ${bad[0].at(-1)} would do.`} This is a part of the primes, not the proof.`];
    }
    if (!isPrime(p) || p > 23) no('"p" must be a prime up to 23');
    const per = Math.min(p, 10), w = Math.floor(320 / per) - 4, cx = (r) => 2 + (r % per) * (w + 4), cy = (r) => 4 + Math.floor(r / per) * 38, foot = cy(p - 1) + 38;
    const row = (cls) => upTo(p).map((r) => cell(cx(r), cy(r), w, 32, r, cls(r))).join('');
    if (show === 'add') {
      if (![x, y].every((r) => whole(r, 1) && r < p) || x + y < p) no('it needs x and y below p, with x + y at least p');
      const r = (x + y) % p;
      return [320, foot + 20, `The remainders modulo ${p} are ${and(upTo(p))}. ${x} + ${y} is ${r}.`, row((a) => (a === r ? 'hit' : 'in')) + left(4, foot + 14, `${x} + ${y} = ${x + y}, and ${x + y} − ${p} = ${r}`, 'num'), `p = ${p}: these ${p} remainders are all that x, y and z may be. ${x} + ${y} is ${x + y}, and its remainder is ${r}. So in \`ZMod ${p}\`, ${x} + ${y} = ${r}.`];
    }
    if (show === 'nonzero') {
      needs(lean, no, 'x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0');
      return [320, foot, `Of the remainders modulo ${p}, 0 is left out.`, row((a) => (a ? 'in' : 'out')) + path('line', `M${cx(0) + 5} ${cy(0) + 27} L${cx(0) + w - 5} ${cy(0) + 5}`), `p = ${p}: each of x, y and z must be one of the full boxes. The remainder 0 is struck out for all three.`];
    }
    if (show !== 'equation') no(`"show" is ${show}, not primes, add, nonzero or equation`);
    if (!whole(n, 1) || ![x, y, z].every((r) => whole(r, 1) && r < p)) no('it needs "n", and x, y, z from 1 to p − 1');
    const l = x ** n + y ** n, r = z ** n, e = high(n), side = (v) => `${v} = ${Math.floor(v / p)} · ${p} + ${v % p}`;
    if (l % p !== r % p) no(`${x}, ${y}, ${z} is not a solution: the remainders are ${l % p} and ${r % p}`);
    if (l === r) no('the two sides are equal as whole numbers: take an example that shows the difference');
    return [320, 92, `${x}${e} + ${y}${e} = ${l} and ${z}${e} = ${r} have the same remainder ${l % p} modulo ${p}.`, [[`${x}${e} + ${y}${e}`, l], [`${z}${e}`, r]].map(([s, v], i) => left(4, 26 + i * 44, s, 'num') + left(92, 26 + i * 44, side(v)) + cell(262, 5 + i * 44, 50, 34, v % p, 'hit')).join(''),
      `n = ${n} and p = ${p}. ${x}${e} + ${y}${e} is ${l}, and ${z}${e} is ${r}. As whole numbers they differ. Divided by ${p}, both leave the remainder ${l % p}.`];
  },
  // The region without zeros, to scale. The power of the logarithm and the least height are read from the Lean, and c is an example.
  region({ show, c = 1, at }, lean) {
    const no = says('region'), m = lean.replace(/\s+/g, ' ').match(/(\d+) ≤ \|s\.im\| → 1 - c \/ Real\.log \|s\.im\|(?: \^ (\d+))? ≤ s\.re/), top = 12;
    if (!m) no('no “3 ≤ |s.im| → 1 - c / Real.log |s.im| ≤ s.re” in this Lean');
    if (!(c > 0 && c <= 1)) no('"c" must be above 0 and at most 1');
    const T = Number(m[1]), pow = Number(m[2] ?? 1), far = (t) => reach(c, t, pow), what = pow > 1 ? `(log |Im s|)${high(pow)}` : 'log |Im s|';
    if (show === 'widths') {
      if (!Array.isArray(at) || at.length < 2 || at.length > 5 || at.some((t) => !(t >= T))) no(`"at" must be two to five heights from ${T} on`);
      const u = 180 / Math.max(...at.map(far)), y = (i) => 32 + i * 30, one = 200;
      return [320, y(at.length) + 2, `With c = ${c} the edge lies ${at.map((t) => `${digits(far(t))} to the left of 1 at height ${t}`).join(', ')}.`, at.map((t, i) => { const w = far(t) * u; return `<rect class="in" x="${(one - w).toFixed(1)}" y="${y(i) - 8}" width="${w.toFixed(1)}" height="20"/>${left(one + 8, y(i) + 7, digits(far(t)), 'num')}`; }).join('')
        + path('line dash', `M${one} 20 V${y(at.length) - 6}`) + text(one, 15, 'Re s = 1') + left(276, 15, 'height') + at.map((t, i) => text(296, y(i) + 7, t)).join(''), `How far the region reaches to the left of 1, at ${at.length} heights: c divided by ${what}. The same c = ${c} gives every bar. The theorem only says that some c > 0 does it, and ${c} is an example.`];
    }
    const x = (r) => 20 + r * 200, mid = 128, y = (t) => mid - t * 10, H2 = 2 * mid, end = 300, steps = upTo(61).map((i) => T + ((top - T) * i) / 60), sides = [1, -1];
    const axis = path('line', `M${x(0)} ${y(top)} V${y(-top)}`) + path('line dash', `M${x(1)} ${y(top)} V${y(-top)}`) + text(x(0), H2 + 14, '0') + text(x(1), H2 + 14, '1') + left(x(1) + 16, H2 + 14, 'Re s') + sides.map((s) => text(8, y(s * T) + 5, s > 0 ? T : `−${T}`)).join('');
    if (show === 'height') return [320, H2 + 20, `The heights from ${T} up and from −${T} down.`, sides.map((s) => `<rect class="in" x="${x(0)}" y="${Math.min(y(s * T), y(s * top))}" width="${end - x(0)}" height="${(top - T) * 10}"/>`).join('') + axis + text((x(0) + x(1)) / 2, mid + 5, 'nothing is claimed here'),
      `The complex plane, with Im s as the height. The coloured parts are the points with |Im s| at least ${T}. Their edges at ${T} and −${T} belong to them. Both parts go on without end, also to the left and to the right.`];
    if (show !== 'edge') no(`"show" is ${show}, not widths, height or edge`);
    const area = sides.map((s) => `<path class="in" d="M${end} ${y(s * T)} ${steps.map((t) => `L${x(1 - far(t)).toFixed(1)} ${y(s * t).toFixed(1)}`).join(' ')} L${end} ${y(s * top)} Z"/>`).join('');
    return [320, H2 + 20, `With c = ${c} the edge is at ${dec(1 - far(T))} at height ${T}, and at ${dec(1 - far(top))} at height ${top}.`, area + axis, `The region for heights from ${T} to ${top}, and below −${T}, if c were ${c}. Its left edge is part of it. At height ${T} it lies ${digits(far(T))} to the left of 1. At height ${top} that is ${digits(far(top))}. To the right the region goes on without end.`];
  },
};
export const finite = Object.fromEntries(Object.entries(TYPES).map(([type, draw]) => [type, { needs: NEEDS[type], draw }]));
