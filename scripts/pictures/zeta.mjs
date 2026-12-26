// The zeros of the zeta function up to height 120, computed and not copied: Euler-Maclaurin for ζ, and the sign changes of a real function
// on the critical line. scripts/pictures.test.mjs counts all zeros of the strip in another way, so none is missing and none is off the line.
export const ZEROS_TO = 115;
const mul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c], div = ([a, b], [c, d]) => { const n = c * c + d * d; return [(a * c + b * d) / n, (b * c - a * d) / n]; };
/** ζ(re + i im) for re ≥ 0 and 0 < im ≤ 125, as [real, imaginary]. */
export function zeta(re, im) {
  const N = 60, pow = (n, x) => { const r = n ** -x, a = -im * Math.log(n); return [r * Math.cos(a), r * Math.sin(a)]; }; // n^-(x + i im)
  let sum = [0, 0]; const add = ([a, b]) => { sum = [sum[0] + a, sum[1] + b]; };
  for (let n = 1; n < N; n++) add(pow(n, re));
  add(div(pow(N, re - 1), [re - 1, im])); add(pow(N, re).map((x) => x / 2));
  let p = mul([re, im], pow(N, re + 1)); // s (s+1) … N^(-s-2k+1) / (2k)!, times the Bernoulli number
  const bernoulli = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6, -3617 / 510, 43867 / 798, -174611 / 330];
  let f = 2;
  bernoulli.forEach((b, i) => { const k = 2 * i + 1; add(p.map((x) => (x * b) / f)); p = mul(mul(p, [re + k, im]), [re + k + 1, im]).map((x) => x / (N * N)); f *= (k + 2) * (k + 3); });
  return sum;
}
const theta = (t) => (t / 2) * Math.log(t / (2 * Math.PI)) - t / 2 - Math.PI / 8 + 1 / (48 * t) + 7 / (5760 * t ** 3);
/** Real, with the same zeros as ζ(1/2 + it). */
export const hardy = (t) => mul([Math.cos(theta(t)), Math.sin(theta(t))], zeta(0.5, t))[0];
let found;
/** The heights t of the zeros 1/2 + it with 0 < t < 120, in order. */
export function zeros() {
  if (found) return found;
  found = [];
  for (let a = 10, x = hardy(a); a < 120; a += 0.1) {
    const y = hardy(a + 0.1);
    if (x * y < 0) { let [lo, hi] = [a, a + 0.1]; while (hi - lo > 1e-9) { const m = (lo + hi) / 2; if (hardy(m) * x > 0) lo = m; else hi = m; } found.push((lo + hi) / 2); }
    x = y;
  }
  return found;
}
/** Those at most `d` away from T. */
export const zerosNear = (T, d) => zeros().filter((t) => Math.abs(t - T) <= d);
