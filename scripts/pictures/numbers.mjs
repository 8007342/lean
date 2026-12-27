// Pictures about whole numbers, primes, sums and products, and the two boxes of `implies`. How to add a type: ../human-pictures.mjs.
import { and, cell, dec, dot as mark, lines, near, text, upTo } from './base.mjs';
import { ZEROS_TO, zerosNear } from './zeta.mjs';

/** The prime factors of m > 0 in order, each as often as it divides. */
export function factors(m) {
  if (!(m > 0)) throw new Error(`no prime factors for ${m}`);
  const out = [];
  for (let p = 2; m > 1; p++) while (m % p === 0) { out.push(p); m /= p; }
  return out;
}
const primes = (m) => [...new Set(factors(m))];
// Functions that a picture may draw, by the name in the data: { at(n, k), sup(n) }, for n > 0.
export const FUNCTIONS = {
  // Erdős 889: the primes that divide n + k and none of n, …, n + k - 1. Such a prime is larger than k when k > 0. So two of
  // them have a product of at least (k + 1)(k + 2), and from the k on where that is more than n + k, no value exceeds 1.
  newPrimes: {
    at: (n, k) => primes(n + k).filter((p) => upTo(k).every((i) => (n + i) % p)).length,
    sup(n) { let most = 0; for (let k = 0; !k || (k + 1) * (k + 2) <= n + k || most < 1; k++) most = Math.max(most, this.at(n, k)); return most; },
  },
};

const isPrime = (m) => m > 1 && factors(m).length === 1;
let sieve = [], known = -1;
/** The primes up to x. */
export function primesTo(x) {
  if (x > known) {
    known = Math.max(100, Math.floor(x));
    const out = new Uint8Array(known + 1); sieve = [];
    for (let p = 2; p <= known; p++) if (!out[p]) { sieve.push(p); for (let m = p * p; m <= known; m += p) out[m] = 1; }
  }
  return sieve.filter((p) => p <= x);
}
const EULER = 0.5772156649015329; // Euler's constant γ, the only number here that is not computed
let meissel;
// Things that a picture may compute for a few x. `lean` must stand in the Lean of the card, so that the picture is about it; `from` is the
// smallest x. A sum has a `term` for each prime up to x and `minus`: what is taken away once, after the sum. `room` is how far from 0 the
// rest may be, with a constant C. A product has the factors 1 - 1/p. The value of nextPrime is the smallest prime that is at least n.
export const LAWS = {
  mertensFirst: { lean: 'Real.log p / p - Real.log x', from: 1, term: (p) => Math.log(p) / p, each: '(log p)/p', minus: (x) => [['log x', Math.log(x)]], room: (x, C) => C, bound: 'C' },
  mertensSecond: { lean: '1 / (p : ℝ) - Real.log (Real.log x) - M', from: 2, term: (p) => 1 / p, each: '1/p', bound: 'C / log x', room: (x, C) => C / Math.log(x),
    minus: (x) => [['log(log x)', Math.log(Math.log(x))], ['M', meissel ??= primesTo(1e5).reduce((a, p) => a + Math.log(1 - 1 / p) + 1 / p, EULER)]] },
  mertensThird: { lean: '(1 - 1 / (p : ℝ))', from: 1, product: true, value: (x) => Math.log(x) * primesTo(x).reduce((a, p) => a * (1 - 1 / p), 1), limit: Math.exp(-EULER) },
  zetaZeros: { lean: '|s.im - T| ≤ 1 / 2}.ncard : ℝ) ≤ C * Real.log T', from: 2, to: ZEROS_TO, letter: 'T', count: true, value: (T) => zerosNear(T, 0.5).length, bound: 'C log T', room: (T, C) => C * Math.log(T) },
  nextPrime: { lean: 'n ≤ p ∧ p.Prime', from: 0, whole: true, value: (n) => { let p = n; while (!isPrime(p)) p++; return p; } },
};
/** The sum over the primes up to x, minus what is taken away; or the value of the law at x. */
export const lawAt = (f, x) => { const L = LAWS[f]; return L.term ? primesTo(x).reduce((a, p) => a + L.term(p), 0) - L.minus(x).reduce((a, [, v]) => a + v, 0) : L.value(x); };
const law = (type, f, lean, xs) => {
  const L = LAWS[f], no = (why) => { throw new Error(`the picture “${type}”: ${why}`); };
  if (!L) no(`there is no law “${f}”, only ${Object.keys(LAWS).join(', ')}`);
  if (!lean.replace(/\s+/g, ' ').includes(L.lean)) no(`${f} is about “${L.lean}”, and that is not in this Lean`);
  for (const x of xs) if (typeof x !== 'number' || x < L.from || x > (L.to ?? 1e6) || (L.whole && !Number.isInteger(x))) no(`${x} must be a ${L.whole ? 'whole ' : ''}number from ${L.from} to ${L.to ?? 1000000}`);
  return [L, no];
};

// Numbers left out by the statement, and the bound, as they stand in the Lean.
const inSet = (lean) => lean.match(/\{(\d+(?:,\s*\d+)*)\}/)?.[1].split(',').map(Number) ?? [];
const below = (lean) => { const m = lean.match(/(\d+) < /); if (!m) throw new Error('no “1 < …” in this Lean'); return Number(m[1]); };

/** The numbers of `Finset.Ioc from to` or `Finset.Icc from to` in ℕ. With a real x ≥ 0 the upper end is ⌊x⌋₊. */
export function interval({ set, from, to, x }) {
  const end = x === undefined ? to : Math.floor(x), first = set === 'Ioc' ? from + 1 : from;
  return { end, all: upTo(end + 1).filter((m) => m >= first) };
}
const MOST_TICKS = 16; // more numbers than this cannot be read on a phone
// What each picture needs from the data. `f` is the name of a function above.
const NEEDS = { factors: ['n', 'k'], range: ['n', 'k'], divides: ['n', 'k'], sup: ['f', 'name', 'n', 'to'], outside: ['to'], bound: ['f', 'name', 'from', 'to'], implies: ['if', 'then', 'not'], interval: ['set', 'from'], line: ['set'], series: ['f', 'x'], points: ['f', 'at'], grid: ['to'] };
// Whole numbers on a line from the first tick on: a full dot for each one in `kept`, an empty one for the others. Gives [body, place of a number].
function dots(ticks, kept, y, left = 318) {
  const step = 290 / (ticks.length - 1), at = (m) => (15 + (m - ticks[0]) * step).toFixed(1), r = Math.min(8, step * 0.38).toFixed(1);
  return [(left === 318 ? '' : `<path class="line" d="M${left} ${y} H${(15 - r).toFixed(1)}"/>`) + ticks.map((m) => `<path class="line" d="M${(Number(at(m)) + Number(r)).toFixed(1)} ${y} H${m === ticks.at(-1) ? 318 : (Number(at(m + 1)) - Number(r)).toFixed(1)}"/>${kept.includes(m) ? `<g class="dot"><circle cx="${at(m)}" cy="${y}" r="${r}"/></g>` : `<circle class="out" cx="${at(m)}" cy="${y}" r="${r}"/>`}${text(at(m), y + 26, String(m).replace('-', '−'), kept.includes(m) ? 'num' : '')}`).join(''), at];
}
const TYPES = {
  factors({ n, k }) {
    const m = n + k, all = factors(m), one = primes(m), w = 44, x = (i) => 96 + i * 62;
    const body = text(44, 52, `${m} =`, 'big') + all.map((p, i) => { const again = all.indexOf(p) < i; return cell(x(i), 26, w, 40, p, again ? 'out' : 'in') + text(x(i) + w / 2, 86, again ? 'again' : `prime ${one.indexOf(p) + 1}`) + (i ? text(x(i) - 9, 52, '×') : ''); }).join('');
    return [x(all.length), 96, `${m} is ${all.join(' times ')}. Different primes: ${and(one)}.`, body,
      `n = ${n}, k = ${k}: the primes that divide ${m} are ${and(one)}. ${all.length > one.length ? 'A prime that divides more than once counts once. ' : ''}That makes ${one.length}, before the primes of earlier numbers are taken away.`];
  },
  range({ n, k }) {
    const w = Math.min(56, Math.floor(260 / (k + 1)) - 4), x = (i) => 40 + i * (w + 4) + (i === k ? 14 : 0), y = 44;
    const body = text(14, 26, 'i') + text(14, y + 25, 'n + i', '', 'start').replace('x="14"', 'x="2"') + upTo(k).map((i) => text(x(i) + w / 2, 26, i, 'num') + cell(x(i), y, w, 40, n + i, 'in')).join('')
      + cell(x(k), y, w, 40, n + k, 'out') + text(x(k) + w / 2, 104, 'n + k') + (k ? text((x(0) + x(k - 1) + w) / 2, 104, 'the earlier numbers') : '');
    return [x(k) + w + 8, 114, `The earlier numbers are ${and(upTo(k).map((i) => n + i))}. The number ${n + k} is not one of them.`, body,
      `n = ${n}, k = ${k}: range ${k} holds ${and(upTo(k))}. So n + i is ${and(upTo(k).map((i) => n + i), 'or')}. The number n + k = ${n + k} comes after them.`];
  },
  divides({ n, k }) {
    const m = n + k, rows = primes(m), w = 60, x = (i) => 46 + i * (w + 4), y = (r) => 46 + r * 44, kept = rows.filter((p) => upTo(k).every((i) => (n + i) % p));
    const hit = (p) => upTo(k).map((i) => n + i).filter((a) => a % p === 0);
    const body = upTo(k).map((i) => text(x(i) + w / 2, 32, n + i, 'num')).join('') + text(x(k) + 34, 32, 'so it is') + rows.map((p, r) => text(20, y(r) + 23, p, 'big')
      + upTo(k).map((i) => ((n + i) % p ? `<rect class="off" x="${x(i)}" y="${y(r)}" width="${w}" height="36" rx="4"/>${text(x(i) + w / 2, y(r) + 23, 'no')}` : `<rect class="hit" x="${x(i)}" y="${y(r)}" width="${w}" height="36" rx="4"/>${text(x(i) + w / 2, y(r) + 23, 'divides', 'num')}`)).join('')
      + text(x(k) + 34, y(r) + 23, kept.includes(p) ? 'kept' : 'dropped', 'num')).join('');
    return [x(k) + 72, y(rows.length) + 2, rows.map((p) => `${p} divides ${hit(p).length ? and(hit(p)) : 'none of the earlier numbers'}, so it is ${kept.includes(p) ? 'kept' : 'dropped'}.`).join(' '), body,
      `n = ${n}, k = ${k}: the primes that divide ${m} are ${and(rows)}. ${rows.map((p) => (hit(p).length ? `${p} also divides ${and(hit(p))}, so it is dropped.` : `${p} divides none of ${and(upTo(k).map((i) => n + i))}, so it is kept.`)).join(' ')} So v(${n}, ${k}) = ${kept.length}.`];
  },
  sup({ f, name, n, to }) {
    const v = upTo(to + 1).map((k) => FUNCTIONS[f].at(n, k)), most = Math.max(...v), w = 26, x = (k) => 34 + k * w, h = 34, base = 26 + most * h;
    const body = v.map((a, k) => `<rect class="${a === most ? 'hit' : 'in'}" x="${x(k)}" y="${base - a * h}" width="${w - 6}" height="${a * h}"/>${text(x(k) + 10, base - a * h - 5, a, 'num')}${text(x(k) + 10, base + 17, k)}`).join('')
      + `<path class="line" d="M28 ${base} H${x(to + 1)}"/><path class="line dash" d="M28 ${base - most * h} H${x(to + 1)}"/>` + text(14, base + 17, 'k');
    return [x(to + 1) + 6, base + 26, `The values of ${name}(${n}, k) for k from 0 to ${to} are ${v.join(', ')}.`, body,
      `The values ${name}(${n}, k) for k = 0 to ${to}. The dashed line is at the largest one here, ${most}. The supremum looks at every k, also at those after ${to}.`];
  },
  outside({ to }, lean) {
    const out = inSet(lean), per = 7, w = 40, x = (i) => 4 + (i % per) * (w + 4), y = (i) => 4 + Math.floor(i / per) * 40;
    if (!out.length) throw new Error('the picture “outside” needs a set like {0, 1, 2} in the Lean');
    if (out.some((a) => a > to)) throw new Error(`the picture ends at ${to}, before ${Math.max(...out)}`);
    const body = upTo(to + 1).map((i) => cell(x(i), y(i), w, 34, i, out.includes(i) ? 'out' : 'in') + (out.includes(i) ? `<path class="line" d="M${x(i) + 6} ${y(i) + 28} L${x(i) + w - 6} ${y(i) + 6}"/>` : '')).join('');
    return [4 + per * (w + 4), y(to) + 40, `The numbers from 0 to ${to}. Left out are ${and(out)}.`, body, `The theorem speaks about the numbers that are not struck out, and about every number after ${to}. It leaves out ${and(out)}.`];
  },
  bound({ f, name, from, to }, lean) {
    const out = inSet(lean), b = below(lean), list = upTo(to + 1).filter((n) => n >= from && !out.includes(n)), v = list.map((n) => FUNCTIONS[f].sup(n)), h = 34, w = 300 / list.length, x = (i) => 14 + i * w, base = 26 + Math.max(...v) * h;
    if (v.some((a) => a <= b)) throw new Error(`a value in this picture is not more than ${b}`);
    const body = v.map((a, i) => `<rect class="in" x="${x(i).toFixed(1)}" y="${base - a * h}" width="${(w - 5).toFixed(1)}" height="${a * h}"/>${text((x(i) + (w - 5) / 2).toFixed(1), base - a * h - 5, a, 'num')}${text((x(i) + (w - 5) / 2).toFixed(1), base + 17, list[i])}`).join('')
      + `<path class="line" d="M10 ${base} H316"/><path class="line strong" d="M10 ${base - b * h} H316"/>` + text(4, base - b * h + 5, b, 'num') + text(4, base + 17, 'n');
    return [320, base + 26, `For n = ${and(list)}, ${name}(n) is ${and(v)}. Each is more than ${b}.`, body,
      `The height of a bar is ${name}(n), for each n from ${from} to ${to} that is not left out. The thick line is at ${b}. Every bar must go above it: to reach it is not enough. These are examples, not the proof.`];
  },
  interval(p, lean) {
    const { set, from, to, x, only } = p, no = (why) => { throw new Error(`the picture “interval”: ${why}`); }, whole = (m) => Number.isInteger(m) && m >= 0;
    if (!['Ioc', 'Icc'].includes(set)) no(`"set" is ${set}, not Ioc or Icc`);
    if (!whole(from)) no('"from" must be a natural number');
    if ((to === undefined) === (x === undefined)) no('it needs either "to", a natural number, or "x", a real number whose ⌊x⌋₊ is the upper end');
    if (to !== undefined && !whole(to)) no('"to" must be a natural number');
    if (x !== undefined && !(typeof x === 'number' && x >= 0 && x < 1e6)) no('"x" must be a number, and not negative');
    if (only !== undefined && only !== 'prime') no(`"only" is ${only}, and the one choice is prime`);
    // The picture must be about this Lean: the same kind of interval, of natural numbers, with the same lower end and ⌊ ⌋₊ if x is given.
    const there = lean.match(new RegExp(`(?<!\\bSet\\.)\\b${set}\\s+(\\S+)`));
    if (!there) no(`there is no Finset.${set} in this Lean`);
    if (/^\d+$/.test(there[1]) && Number(there[1]) !== from) no(`"from" is ${from}, but the Lean has ${set} ${there[1]}`);
    if (x !== undefined && !lean.includes('⌋₊')) no('"x" is given, but there is no ⌊…⌋₊ in this Lean');
    if (only && !/\.Prime\b/.test(lean)) no('"only" is prime, but there is no .Prime in this Lean');
    const { end, all } = interval(p), kept = only ? all.filter(isPrime) : all;
    const left = Math.max(0, Math.min(from, end) - 1), ticks = upTo(Math.max(from, end) + 2).filter((m) => m >= left);
    if (ticks.length > MOST_TICKS) no(`${ticks.length} numbers, and ${MOST_TICKS} is the most: take closer ends`);
    const y = 62, top = `⌊${x}⌋₊ = ${end}`, [row, at] = dots(ticks, kept, y);
    const body = row
      + (x === undefined ? '' : `<path class="line strong" d="M${at(x)} ${y - 26} V${y + 11}"/>${text(Math.min(270, Math.max(50, at(x))), y - 34, `x = ${x}`, 'num')}`);
    const name = `${set} ${from} ${end}`, ends = end < from ? `The upper end ${end} is below ${from}, so it holds no number.`
      : `${from} is ${all.includes(from) ? 'in' : 'out'}, ${end === from ? '' : `${end} is ${all.includes(end) ? 'in' : 'out'}, `}and ${end + 1} is out.`;
    const what = only ? 'primes' : 'numbers', list = kept.length ? `the ${what} in it, ${and(kept)}.` : `none, because it has no ${what}.`;
    return [320, 100, `${x === undefined ? '' : `${top}. `}${name}: ${ends} Full dots: ${list}`, body, `${x === undefined ? '' : `For x = ${x} the upper end is \`⌊${x}⌋₊\` = ${end}. `}\`${name}\`: ${ends}${only && all.length ? ` It holds ${all.length === 1 ? 'only' : 'every number from'} ${all.length === 1 ? all[0] : `${all[0]} to ${all.at(-1)}`}.` : ''} Full dots: ${list}`];
  },
  implies(p) {
    let y = 4, body = '';
    for (const [a, b, cls] of [[`If ${p.if}`, `then ${p.then}`, 'in'], [`If ${p.not}`, 'the theorem says nothing', 'out']]) {
      const rows = [...lines(a).map((t) => [t, 'num']), ...lines(b).map((t) => [t, cls === 'in' ? 'num' : ''])], h = 20 + rows.length * 24;
      body += `<rect class="${cls}" x="4" y="${y}" width="312" height="${h}" rx="8"/>${rows.map(([t, c], i) => text(160, y + 27 + i * 24, t, c)).join('')}`;
      y += h + 8;
    }
    return [320, y, `If ${p.if}, then ${p.then}. If ${p.not}, nothing is claimed.`, body, 'The theorem is the upper box only.'];
  },
  // Which numbers a letter may stand for: whole numbers as dots, or the real numbers above one number as a thick line.
  line({ set, to, atLeast, without, only, above }, lean) {
    const no = (why) => { throw new Error(`the picture “line”: ${why}`); };
    if (set === 'ℝ≥0∞') {
      if (!lean.includes(set)) no(`${set} is not in this Lean`);
      const x = (v) => 60 + v * 50, y = 30;
      return [320, 66, 'The real numbers from 0 on, and infinity.', `<path class="line dash" d="M4 ${y} H${x(0) - 6}"/><path class="line strong" d="M${x(0)} ${y} H262"/><path class="line strong dash" d="M262 ${y} H296"/>` + mark(x(0), y, 7) + mark(302, y, 7) + upTo(4).map((v) => (v ? `<path class="line" d="M${x(v)} ${y - 6} V${y + 6}"/>` : '') + text(x(v), y + 28, v, 'num')).join('') + text(302, y + 28, '∞', 'num') + text(20, y + 28, '−1'),
        'A value may be any real number from 0 on, or infinity. Both ends are full dots, because 0 and infinity are allowed. No value is negative.'];
    }
    if (!['ℕ', 'ℤ', 'ℝ'].includes(set)) no(`"set" is ${set}, not ℕ, ℤ, ℝ or ℝ≥0∞`);
    if (!new RegExp(`: ${set}(?![\\p{L}∞≥])`, 'u').test(lean)) no(`nothing in this Lean is of the kind ${set}`);
    if (set === 'ℝ') {
      const closed = atLeast !== undefined, end = closed ? atLeast : above;
      if (closed && above !== undefined) no('it takes "above" or "atLeast", not both');
      const m = lean.match(new RegExp(`(?<![\\d./])${end} ${closed ? '≤' : '<'} ([\\p{L}]+)(?![\\p{L}\\d])`, 'u'));
      if (!Number.isInteger(end) || !m) no('for ℝ it needs "above", a number a with “a < …” in this Lean, or "atLeast", with “a ≤ …”');
      const ticks = upTo(6).map((v) => end - 2 + v), x = (v) => 30 + (v - ticks[0]) * 52, y = 30;
      return [320, 66, `The real numbers ${closed ? `from ${end} on. ${end} itself is one of them.` : `above ${end}. ${end} itself is left out.`}`, `<path class="line" d="M4 ${y} H${x(end) - 8}"/><path class="line strong" d="M${x(end) + 8} ${y} H310 M302 ${y - 7} L311 ${y} L302 ${y + 7}"/>${closed ? mark(x(end), y, 8) : `<circle class="out" cx="${x(end)}" cy="${y}" r="8"/>`}` + ticks.map((v) => (v === end ? '' : `<path class="line" d="M${x(v)} ${y - 5} V${y + 5}"/>`) + text(x(v), y + 28, String(v).replace('-', '−'), v > end || (closed && v === end) ? 'num' : '')).join(''),
        `${m[1]} may be any real number on the thick line, also one between two whole numbers. The ${closed ? `full dot says that ${end} itself is allowed. Everything to the left of it is left out.` : `empty dot says that ${end} itself is left out. So is everything to the left of it.`}`];
    }
    if (!Number.isInteger(to) || to < 1) no('it needs "to", the last number to draw');
    if (without !== undefined && !lean.includes(`≠ ${without}`)) no(`“≠ ${without}” is not in this Lean`);
    if (atLeast !== undefined && !(Number.isInteger(atLeast) && / ≤ \p{L}/u.test(lean))) no('"atLeast" must be a whole number, and the Lean must have “… ≤ p”');
    if (only !== undefined && !(only === 'prime' && /\.Prime\b/.test(lean))) no('"only" can only be prime, and only where the Lean has .Prime');
    const first = set === 'ℤ' ? -to : Math.max(0, (atLeast ?? 0) - 2), ticks = upTo(to - first + 1).map((i) => first + i), kept = ticks.filter((m) => m !== without && m >= (atLeast ?? first) && (!only || isPrime(m)));
    if (ticks.length > MOST_TICKS) no(`${ticks.length} numbers, and ${MOST_TICKS} is the most`);
    if (!kept.length) no('no number is left');
    const [body] = dots(ticks, kept, 24, set === 'ℤ' || first > 0 ? 2 : 318), goes = set === 'ℤ' ? 'The line goes on without end on both sides.' : 'The line goes on to the right without end.';
    const what = `${only ? 'primes' : 'whole numbers'}${atLeast === undefined ? '' : ` that are at least ${atLeast}`}`;
    return [320, 62, `Full dots: ${and(kept)}. ${goes}`, body, `Full dots are the ${what}${without === undefined ? '' : `, with ${without} left out`}. ${atLeast !== undefined && kept.includes(atLeast) ? `${atLeast} itself is one of them. ` : ''}${set === 'ℕ' && atLeast === undefined ? 'The first one is 0. ' : ''}${goes}`];
  },
  // One x: the term of each prime side by side; with `minus` the whole sum above what is taken away from it; or the factors of a product.
  series({ f, x, minus }, lean) {
    const [L, no] = law('series', f, lean, [x]), ps = primesTo(x);
    if (!L.term && !L.product) no(`${f} is not a sum or a product`);
    if (!ps.length || ps.length > 6) no(`there are ${ps.length} primes up to ${x}, and it can show 1 to 6`);
    if (L.product) {
      if (minus) no('nothing is taken away from a product');
      let [a, b] = [1, 1]; for (const p of ps) { a *= p - 1; b *= p; }
      const gcd = (m, n) => (n ? gcd(n, m % n) : m), g = gcd(a, b), w = 44, frac = (cx, m, n) => text(cx, 40, m, 'num') + `<path class="line" d="M${cx - 13} 46 H${cx + 13}"/>` + text(cx, 62, n, 'num'), at = (i) => 4 + i * (w + 14);
      return [Math.max(320, at(ps.length + 1) + w), 100, `The product for x = ${x}: ${ps.map((p) => `${p - 1}/${p}`).join(' times ')} is ${a / g}/${b / g}.`,
        ps.map((p, i) => `<rect class="in" x="${at(i)}" y="18" width="${w}" height="54" rx="4"/>${frac(at(i) + w / 2, p - 1, p)}${text(at(i) + w / 2, 92, `p = ${p}`)}${text(at(i) + w + 7, 51, i === ps.length - 1 ? '=' : '×')}`).join('') + frac(at(ps.length) + w / 2 + 4, a / g, b / g),
        `x = ${x}: one factor 1 − 1/p for each prime up to x. Together they make ${a / g}/${b / g}, about ${dec(a / b)}.`];
    }
    const v = ps.map(L.term), total = v.reduce((a, b) => a + b, 0);
    if (!minus) {
      const w = 44, h = 90 / Math.max(...v), at = (i) => 10 + i * (w + 8), base = 116;
      return [Math.max(320, at(ps.length)), 138, `${L.each} for the primes up to ${x}: ${ps.map((p, i) => `${near(v[i])} for ${p}`).join(', ')}.`, v.map((a, i) => `<rect class="in" x="${at(i)}" y="${(base - a * h).toFixed(1)}" width="${w}" height="${(a * h).toFixed(1)}"/>${text(at(i) + w / 2, (base - a * h - 6).toFixed(1), near(a), 'num')}${text(at(i) + w / 2, base + 17, `p = ${ps[i]}`)}`).join('') + `<path class="line" d="M4 ${base} H${at(ps.length)}"/>`,
        `The height of each bar is ${L.each}, for each prime up to ${x}, as a real number${v.every((a) => Number(a.toFixed(3)) === a) ? '' : ', rounded to three digits after the point'}. For p = ${ps[0]} it is ${near(v[0])}.`];
    }
    const away = L.minus(x), off = away.reduce((a, [, b]) => a + b, 0), rest = total - off;
    if (away.some(([, a]) => a <= 0)) no(`at x = ${x} something that is taken away is not positive, and a bar cannot show that: take a larger x`);
    if (Math.abs(Number(total.toFixed(3)) - Number(off.toFixed(3)) - Number(rest.toFixed(3))) > 1e-9) no(`at x = ${x} the rounded numbers do not add up for the reader: take another x`);
    const scale = 304 / Math.max(total, off), bars = (list, y, cls) => { let at = 6; return list.map(([name, a]) => { const w = a * scale, q = `<rect class="${cls}" x="${at.toFixed(1)}" y="${y}" width="${w.toFixed(1)}" height="34"/>${text((at + w / 2).toFixed(1), y + 22, name, 'num')}`; at += w; return q; }).join(''); };
    const lo = 6 + Math.min(total, off) * scale, hi = 6 + Math.max(total, off) * scale, low = rest < 0, names = away.map(([n]) => n);
    return [320, 168, `For x = ${x} the sum is ${dec(total)}, and ${dec(off)} is taken away once. ${dec(rest)} remains.`, text(6, 16, `the sum of ${L.each}, one part for each prime p`, '', 'start') + bars(ps.map((p, i) => [`p = ${p}`, v[i]]), 24, 'in') + text(6, 82, `taken away once: ${names.join(' + ')}`, '', 'start') + bars(away, 90, 'hit')
      + `<path class="line dash" d="${[lo, hi].map((x) => `M${x.toFixed(1)} 58 V90 M${x.toFixed(1)} 124 V136`).join(' ')}"/>` + text(6, 156, `what remains: ${dec(total)} − ${dec(off)} = ${dec(rest)}`, 'num', 'start'),
      `x = ${x}: the upper bar is the whole sum, ${dec(total)}. The lower bar, ${dec(off)}, is taken away from it once. ${dec(rest)} remains${low ? ', a negative number' : ''}: its size is the distance between the dashed lines.${names.includes('M') ? ` Here M is ${dec(away.find(([n]) => n === 'M')[1])}, from Mertens’s own formula. The theorem only says that some M exists.` : ''}`];
  },
  // A few x side by side: a dot for the value, and the room that the theorem gives it.
  points({ f, at, C }, lean) {
    if (!Array.isArray(at) || at.length < 3 || at.length > 9 || at.some((x, i) => i && !(x > at[i - 1]))) throw new Error('the picture “points”: "at" must be 3 to 9 numbers that grow');
    const [L, no] = law('points', f, lean, at), v = at.map((x) => lawAt(f, x)), y0 = 18, h = 120, w = 280 / at.length, cx = (i) => (34 + (i + 0.5) * w).toFixed(1);
    if (L.room && !(C > 0)) no('it needs "C", an example of the constant');
    if (!L.room && C !== undefined) no(`${f} has no constant C`);
    const room = L.room ? at.map((x) => L.room(x, C)) : null;
    if (room) v.forEach((a, i) => { if (Math.abs(a) > room[i]) no(`at x = ${at[i]} the value ${dec(a)} is outside: C = ${C} is too small`); });
    const top = room ? Math.max(...room) : L.limit ? Math.max(...v, L.limit) * 1.15 : Math.max(...v) + 2, bottom = room && !L.count ? -top : 0, y = (a) => (y0 + ((top - a) / (top - bottom)) * h).toFixed(1);
    const dot = v.map((a, i) => `<g class="dot"><circle cx="${cx(i)}" cy="${y(a)}" r="5"/></g>${text(cx(i), y0 + h + 20, at[i] >= 1e4 ? `10${{ 4: '⁴', 5: '⁵', 6: '⁶' }[Math.log10(at[i])] ?? no(`${at[i]} is too long to write: take 10000, 100000 or 1000000`)}` : at[i])}`).join(''), axis = text(12, y0 + h + 20, L.whole ? 'n' : L.letter ?? 'x');
    const label = `${at.map((x, i) => `${x}: ${L.whole || L.count ? v[i] : dec(v[i])}`).join(', ')}.`;
    if (L.whole) return [320, 164, `The smallest prime that is at least n, for n = ${label}`, at.map((n, i) => `<rect class="in" x="${(cx(i) - w * 0.35).toFixed(1)}" y="2" width="${(w * 0.7).toFixed(1)}" height="${(y(n) - 2).toFixed(1)}"/>`).join('') + dot + v.map((p, i) => text(cx(i), Number(y(p)) - 9, p, 'num')).join('') + axis,
      `Below each bar stands n. The bar begins at the height n and goes up without end: these are the numbers that are at least n. The dot is the first prime there: ${v.join(', ')}. These are a few n, not the proof.`];
    if (L.count) return [320, 164, `The number of zeros for T = ${label} With C = ${C} it must be at most ${L.bound}.`, room.map((a, i) => `<rect class="in" x="${(cx(i) - w * 0.35).toFixed(1)}" y="${y(a)}" width="${(w * 0.7).toFixed(1)}" height="${(y(0) - y(a)).toFixed(1)}"/>`).join('') + `<path class="line" d="M30 ${y(0)} H316"/>` + dot + v.map((a, i) => text(cx(i), Number(y(a)) - 9, a, 'num')).join('') + axis,
      `A dot is the number of zeros in the window at T: ${and(v)}. The box is as high as C log T, here with C = ${C}. This C is an example, and these are a few T, not the proof.`];
    if (room) return [320, 164, `What remains for x = ${label} With C = ${C} it must be at most ${L.bound} away from 0.`, room.map((a, i) => `<rect class="in" x="${(cx(i) - w * 0.35).toFixed(1)}" y="${y(a)}" width="${(w * 0.7).toFixed(1)}" height="${(y(-a) - y(a)).toFixed(1)}"/>`).join('') + `<path class="line" d="M30 ${y(0)} H316"/>` + text(14, Number(y(0)) + 5, '0') + dot + axis,
      `A dot is the prime sum minus ${L.minus(at[0]).map(([n]) => n).join(' minus ')}. The box is the room for it: at most ${L.bound} away from 0. ${L.bound === 'C' ? `With C = ${C} it is the same box for every x.` : `C = ${C} for every x, and the boxes get smaller because log x grows.`}${f === 'mertensSecond' ? ` M is ${dec(L.minus(2)[1][1])} for every x.` : ''} This C is an example, and these are a few x, not the proof.`];
    return [320, 164, `The value for x = ${label} The line is at ${dec(L.limit)}.`, `<path class="line dash" d="M30 ${y(L.limit)} H316"/>` + text(14, Number(y(L.limit)) + 5, 'c', 'num') + `<path class="line" d="M30 ${y(0)} H316"/>` + text(14, Number(y(0)) + 5, '0') + dot + axis,
      `A dot is log x times the product, for x = ${and(at)}. The dashed line is at ${dec(L.limit)}, the limit that Mertens found. The theorem says that there is such a line above 0, but not where. These are a few x, not the proof.`];
  },
  // x⁴ − y⁴ for small x and y.
  grid({ to }, lean) {
    if (!lean.includes('x ^ 4 - y ^ 4')) throw new Error('the picture “grid”: “x ^ 4 - y ^ 4” is not in this Lean');
    if (!(Number.isInteger(to) && to >= 2 && to <= 4)) throw new Error('the picture “grid”: "to" must be 2, 3 or 4');
    const w = 60, all = upTo(to).map((i) => i + 1), v = (x, y) => x ** 4 - y ** 4, x0 = 62, at = (i) => x0 + (i - 1) * (w + 4), square = (m) => m > 0 && Number.isInteger(Math.sqrt(m));
    if (all.some((x) => all.some((y) => square(v(x, y))))) throw new Error('the picture “grid”: a square, against the theorem');
    const body = all.map((y) => text(at(y) + w / 2, 18, `y = ${y}`)).join('') + all.map((x) => text(30, 26 + (x - 1) * 40 + 23, `x = ${x}`) + all.map((y) => cell(at(y), 26 + (x - 1) * 40, w, 36, String(v(x, y)).replace('-', '−'), x === y ? 'out' : v(x, y) < 0 ? 'hit' : 'in')).join('')).join('');
    return [at(to) + w + 6, 30 + to * 40, `x⁴ − y⁴ for x and y from 1 to ${to}: ${all.map((x) => all.map((y) => v(x, y)).join(', ')).join('; ')}.`, body,
      `Each box is x⁴ − y⁴. Below the dashed boxes the result is positive, and none of these numbers is a square. Above them it is negative, such as 1⁴ − 2⁴ = −15. In the dashed boxes it is 0 = 0², and z = 0 is not allowed.`];
  },
};
export const numbers = Object.fromEntries(Object.entries(TYPES).map(([type, draw]) => [type, { needs: NEEDS[type], draw }]));
