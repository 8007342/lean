-- polya-vinogradov-walk: S(N) = sum over 0 <= n < N of chi(n), for chi the Legendre symbol modulo the prime q = 101
-- (a primitive character), over two periods, against the proved bound sqrt(q) (1 + log q). Run from the repository root.
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local q = 101
local function powmod(b, e, m)
  local r = 1
  b = b % m
  while e > 0 do
    if e % 2 == 1 then r = r * b % m end
    b, e = b * b % m, e // 2
  end
  return r
end
local function chi(n)
  if n % q == 0 then return 0 end
  return powmod(n, (q - 1) // 2, q) == 1 and 1 or -1
end
local bound = math.sqrt(q) * (1 + math.log(q))
local P = N.frame { x0 = 0, x1 = 2 * q, y0 = -60, y1 = 60, L = 30 }
P:add(string.format('<rect class="s1" x="%s" y="%s" width="%s" height="%s"/>', N.f(P.X(0)), N.f(P.Y(bound)), N.f(P.X(2 * q) - P.X(0)), N.f(P.Y(-bound) - P.Y(bound))))
local pts, s, lo, hi = { { 0, 0 } }, 0, 0, 0
for n = 0, 2 * q - 1 do
  s = s + chi(n)
  pts[#pts + 1] = { n + 1, s }
  lo, hi = math.min(lo, s), math.max(hi, s)
end
P:axes({ { 0, '0' }, { q, '101' }, { 2 * q, 'N = 202' } }, { { -bound, string.format('−%.0f', bound) }, { 0, '0' }, { bound, string.format('%.0f', bound) } }, 0)
P:curve(pts)
P:text(q, bound - 12, string.format('proved: |S| ≤ √q (1 + log q) ≈ %.1f', bound), 'middle')
N.write('polya-vinogradov-walk', P:svg(string.format('A graph of the sum of the Legendre symbol modulo 101 over n from 0 to N, for N up to 202. The walk goes up and down by one at each step, stays between %d and %d, and is back at 0 after each full period. It stays inside a shaded band of height plus and minus %.1f, the proved bound.', lo, hi, bound)),
  string.format('The sums of the Legendre symbol modulo 101, a primitive character, over two periods. Every sum over an interval is a difference of two values here; the walk stays between −%d and %d, inside the proved band.', -lo, hi))
