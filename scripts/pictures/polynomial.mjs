// Pictures for the cards about the values of a polynomial (openspec/changes/human-proof-cards/design.md, section 4). The rules are
// those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption].
import { cell, lineTo, refuse, text, upTo } from './base.mjs';
import { need } from './spin.mjs';

const SUM = '∑ i ∈ Finset.range (d + 1), a i * (n : ℤ) ^ i', FAR = '∃ n ≥ N, ∃ b c : ℤ', PRODUCT = '1 < |b| ∧ 1 < |c| ∧', NOT_CONSTANT = '(hd : 1 ≤ d) {a : ℕ → ℤ} (ha : a d ≠ 0)';
/** The coefficients a 0, a 1, …: Euler's n² + n + 41, and 2 n + 1. */
export const EULER = [41, 1, 1], ODD = [1, 2], TWO = [2, 0], AT = 3, FROM = 8;
/** The sum of the statement, for a place n. */
export const value = (a, n) => a.reduce((s, c, i) => s + c * n ** i, 0);
/** The smallest divisor of m that is larger than 1. So m is a prime if this is m. */
export const divisor = (m) => { for (let d = 2; d * d <= m; d++) if (m % d === 0) return d; return m; };
export const prime = (m) => m > 1 && divisor(m) === m;
export const START = upTo(41).findIndex((n) => !prime(value(EULER, n)));
const long = (v) => (v < 10000 ? String(v) : String(v).replace(/\B(?=(\d{3})+$)/g, ',')), up = '⁰¹²';

function spelled(_, lean) {
  need('spelled', lean, SUM); const x = [30, 88, 182, 282], y = (r) => 26 + 26 * r, parts = EULER.map((c, i) => c * AT ** i), head = ['i', 'a i', `${AT} to the power i`, 'product'];
  return [320, 152, `The sum for d = ${EULER.length - 1} and n = ${AT}, line by line. The numbers in front are ${EULER.join(', ')}. The products are ${parts.join(', ')}. The sum is ${value(EULER, AT)}.`, head.map((h, k) => text(x[k], y(0), h, 'num')).join('') + lineTo([[10, 36], [314, 36]], 'line') + EULER.map((c, i) => [i, c, `${AT}${up[i]} = ${AT ** i}`, parts[i]].map((s, k) => text(x[k], y(i + 1), String(s))).join('')).join('') + lineTo([[10, 114], [314, 114]], 'line') + text(x[2], 134, 'the value', 'num') + text(x[3], 134, String(value(EULER, AT)), 'num'),
    `An example with d = ${EULER.length - 1} and the numbers ${EULER.join(', ')} in front. This is n² + n + 41. At the place n = ${AT} the value is ${parts.join(' + ')} = ${value(EULER, AT)}.`];
}
function constanttwo(_, lean) {
  need('constanttwo', lean, NOT_CONSTANT); const v = upTo(8).map((n) => value(TWO, n)); if (!v.every(prime)) refuse('constanttwo')('every value must be a prime');
  return [320, 92, `The places n = 0 to ${v.length - 1}. The value is ${v[0]} at each of them.`, text(6, 26, 'n', '', 'start') + text(6, 62, 'value', '', 'start') + v.map((s, n) => text(68 + 33 * n, 26, String(n)) + cell(54 + 33 * n, 42, 28, 30, String(s), 'out')).join(''),
    'What this keeps out: the constant 2, with nothing behind it. Its value is the prime 2 at every place. So the claim would be false for it.'];
}
function odds(_, lean) {
  need('odds', lean, FAR); const v = upTo(12).map((n) => value(ODD, n)), n = v.findIndex((m, i) => i >= FROM && !prime(m)), d = divisor(v[n]), X = (i) => 5 + 26 * i;
  return [320, 128, `The values of 2 n + 1 for n = 0 to ${v.length - 1}. A line marks the place N = ${FROM}. After it, the value ${v[n]} at n = ${n} is marked.`, v.map((m, i) => text(X(i) + 12, 46, String(i)) + cell(X(i), 58, 24, 30, String(m), i === n ? 'hit' : 'out')).join('') + lineTo([[X(FROM) - 1, 24], [X(FROM) - 1, 98]], 'line') + text(X(FROM) - 1, 16, `N = ${FROM}`, 'num') + text(X(n) + 12, 116, `${d} · ${v[n] / d}`, 'num'),
    `An example: the values of 2 n + 1, and N = ${FROM}. The place n = ${n} will do, since ${v[n]} = ${d} · ${v[n] / d}. The values at ${FROM} and ${n - 1} are primes.`];
}
function echo(_, lean) {
  need('echo', lean, PRODUCT, SUM); const v = value(EULER, 0), rows = upTo(4).map((k) => { const n = v * v * k, m = value(EULER, n); if (m % v || (m / v) % v !== 1) refuse('echo')('each value must be v times a number with the rest 1'); return [n, m, m / v]; });
  return [320, 152, `The values of n² + n + 41 at the places ${rows.map(([n]) => n).join(', ')}. Each is ${v} times a second number.`, text(62, 26, 'n', 'num', 'end') + text(160, 26, 'value', 'num', 'end') + text(176, 26, 'as a product', 'num', 'start') + lineTo([[10, 36], [314, 36]], 'line') + rows.map(([n, m, q], i) => text(62, 60 + 26 * i, long(n), '', 'end') + text(160, 60 + 26 * i, long(m), '', 'end') + text(176, 60 + 26 * i, `= ${v} · ${long(q)}`, '', 'start')).join(''),
    `The values of n² + n + 41 in steps of ${v}² = ${long(v * v)}. The first is ${v}, a prime. Each later one is ${v} times another number larger than 1.`];
}
function forty(_, lean) {
  need('forty', lean, FAR, PRODUCT, SUM); const m = value(EULER, START), d = divisor(m), W = 33, X = (n) => 56 + W * (n % 8), Y = (n) => 10 + 27 * Math.floor(n / 8);
  return [320, 180, `The values of n² + n + 41 for n = 0 to ${START}. The first ${START} are primes. The value at n = ${START} is ${m} = ${d} · ${m / d}.`, upTo(START / 8).map((r) => text(4, Y(8 * r) + 17, `n = ${8 * r}`, '', 'start')).join('') + upTo(START).map((n) => text(X(n) + 15, Y(n) + 17, String(value(EULER, n)))).join('') + `<rect class="out" x="54" y="8" width="264" height="134" rx="4"/>` + text(4, 166, `n = ${START}`, 'num', 'start') + `<rect class="hit" x="55" y="148" width="131" height="27" rx="4"/>` + text(120, 166, `${m} = ${d} · ${m / d}`, 'num'),
    `Euler’s n² + n + 41, with eight values in each line. It gives ${START} primes in a row. Then comes ${m} = ${d} · ${m / d}.`];
}
export const polynomial = Object.fromEntries(Object.entries({ spelled, constanttwo, odds, echo, forty }).map(([k, draw]) => [k, { needs: [], draw }]));
