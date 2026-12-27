// Pictures for the cards about the number 30 and Bonse's inequality (openspec/changes/human-proof-cards/design.md, section 4). The rules
// are those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption].
import { and, cell, lineTo, refuse, text, upTo } from './base.mjs';
import { divisor, prime } from './polynomial.mjs';
import { need } from './spin.mjs';

const THIRTY = '(∀ m, 1 < m → m < 30 → Nat.Coprime m 30 → Nat.Prime m)', KIND = '(∀ m, 1 < m → m < n → Nat.Coprime m n → Nat.Prime m)', SMALLER = 'Nat.nth Nat.Prime n ^ 2 < ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i';
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
/** The numbers m with 1 < m < n that have no common factor with n. */
export const left = (n) => upTo(n).filter((m) => m > 1 && gcd(m, n) === 1);
export const ofTheKind = (n) => left(n).every(prime);
/** The numbers from 1 to LIMIT with the property. */
export const LIMIT = 1000, KINDS = upTo(LIMIT).map((i) => i + 1).filter(ofTheKind);
/** The primes as Lean counts them: nth(0) = 2. */
export const nth = (i) => { let m = 2; for (let k = i; ; m++) if (prime(m) && !k--) return m; };
export const product = (n) => upTo(n).reduce((s, i) => s * nth(i), 1);
const said = (list) => and(list.map(String));

/** The numbers 1 to n in lines of ten. Those that share a factor with n are crossed out, 1 is set apart, and the rest stand in boxes. */
function sieve(n) {
  const X = (m) => 5 + 31 * ((m - 1) % 10), Y = (m) => 12 + 27 * Math.floor((m - 1) / 10), all = upTo(n).map((i) => i + 1), keep = left(n), gone = all.filter((m) => gcd(m, n) > 1);
  return all.map((m) => (keep.includes(m) ? `<rect class="${prime(m) ? 'hit' : 'bad'}" x="${X(m) + 1}" y="${Y(m)}" width="28" height="23" rx="4"/>` : m === 1 ? `<rect class="out" x="${X(m) + 1}" y="${Y(m)}" width="28" height="23" rx="4"/>` : '') + text(X(m) + 15, Y(m) + 16, String(m), keep.includes(m) ? 'num' : '')).join('') + `<path class="line" d="${gone.map((m) => `M${X(m) + 4} ${Y(m) + 20}l22 -17`).join('')}"/>`;
}
function thirty(_, lean) {
  need('thirty', lean, THIRTY); const keep = left(30); if (!keep.every(prime)) refuse('thirty')('all numbers that are left must be primes');
  return [320, 96, `The numbers 1 to 30. All that share a factor with 30 are crossed out. The number 1 is set apart. In boxes stand ${said(keep)}.`, sieve(30),
    `Crossed out: all numbers that share a factor with 30. The boxes hold what is left between 1 and 30: ${said(keep)}. All of them are primes.`];
}
function sixty(_, lean) {
  need('sixty', lean, KIND); const bad = left(60).filter((m) => !prime(m)); if (bad.length !== 1) refuse('sixty')('one number must spoil it');
  const [b] = bad, d = divisor(b);
  return [320, 176, `The numbers 1 to 60. All that share a factor with 60 are crossed out. The number 1 is set apart. In boxes stands what is left. The box of ${b} is red.`, sieve(60),
    `The number 60 does not have the property. The number ${b} is left, in red, and it is no prime: ${b} = ${d} · ${b / d}.`];
}
function tenkind(_, lean) {
  need('tenkind', lean, `${KIND} → n ≤ 30`); const last = 40, X = (m) => 5 + 31 * ((m - 1) % 10), Y = (m) => 12 + 27 * Math.floor((m - 1) / 10); if (!KINDS.length || KINDS.at(-1) !== 30) refuse('tenkind')('30 must be the last');
  return [320, 123, `The numbers 1 to ${last}. In boxes stand the ${KINDS.length} numbers with the property: ${said(KINDS)}.`, upTo(last).map((i) => i + 1).map((m) => (KINDS.includes(m) ? `<rect class="hit" x="${X(m) + 1}" y="${Y(m)}" width="28" height="23" rx="4"/>` : '') + text(X(m) + 15, Y(m) + 16, String(m), KINDS.includes(m) ? 'num' : '')).join(''),
    `In boxes: the numbers with the property. A computer tried all numbers from 1 to ${LIMIT} and found only these ${KINDS.length}. The claim is about all numbers.`];
}
const N = 4;
function fromzero(_, lean) {
  need('fromzero', lean, SMALLER); const P = upTo(N + 1).map(nth), X = (i) => 74 + 44 * i + (i === N ? 22 : 0);
  return [320, 150, `The primes ${said(P)} with their numbers 0 to ${N}. The first ${N} are multiplied, and the next one is squared.`, text(4, 26, 'number i', '', 'start') + text(4, 62, 'prime', '', 'start') + P.map((p, i) => text(X(i) + 17, 26, String(i)) + cell(X(i), 42, 34, 30, String(p), i === N ? 'hit' : 'in')).join('') + lineTo([[74, 82], [74, 88], [X(N - 1) + 34, 88], [X(N - 1) + 34, 82]], 'line') + lineTo([[X(N), 82], [X(N), 88], [X(N) + 34, 88], [X(N) + 34, 82]], 'line') + text((74 + X(N - 1) + 34) / 2, 108, P.slice(0, N).join(' · '), '') + text((74 + X(N - 1) + 34) / 2, 128, `= ${product(N)}`, 'num') + text(X(N) + 17, 108, `${P[N]} · ${P[N]}`) + text(X(N) + 17, 128, `= ${P[N] ** 2}`, 'num'),
    `An example with n = ${N}. The first ${N} primes have the numbers 0 to ${N - 1}. The next prime, ${P[N]}, has the number ${N}.`];
}
export const ROWS = [1, 2, 3, 4, 5];
function race(_, lean) {
  need('race', lean, `∀ n, 4 ≤ n → ${SMALLER}`); const X = (v) => 50 + 64 * Math.log10(v), y = (r) => 40 + 46 * r, tens = [1, 10, 100, 1000], rows = ROWS.map((n) => [n, product(n), nth(n) ** 2]); if (rows.some(([n, p, q]) => (q < p) !== (n >= 4))) refuse('race')('the product must win from n = 4 on');
  const bar = (v, top, cls) => `<rect class="${cls}" x="50" y="${top}" width="${(X(v) - 50).toFixed(1)}" height="14"/>${text((X(v) + 6).toFixed(1), top + 12, String(v), 'num', 'start')}`;
  return [320, 292, `Two bars for each n from 1 to 5: the product of the first n primes, and the square of the next prime. ${rows.map(([n, p, q]) => `n = ${n}: ${p} and ${q}.`).join(' ')}`, tens.map((v) => lineTo([[X(v), 28], [X(v), 36]], 'line') + text(X(v), 22, String(v))).join('') + rows.map(([n, p, q], r) => text(4, y(r) + 20, `n = ${n}`, 'num', 'start') + bar(p, y(r), 'in') + bar(q, y(r) + 17, 'hit')).join('') + '<rect class="in" x="50" y="274" width="14" height="12"/>' + text(70, 285, 'product', '', 'start') + '<rect class="hit" x="140" y="274" width="14" height="12"/>' + text(160, 285, 'square of the next', '', 'start'),
    'The product of the first n primes, and the square of the next one. From one mark at the top to the next, the numbers are ten times as large.'];
}
export const lastOfKind = Object.fromEntries(Object.entries({ thirty, sixty, tenkind, fromzero, race }).map(([k, draw]) => [k, { needs: [], draw }]));
