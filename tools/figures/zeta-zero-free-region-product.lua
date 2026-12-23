-- zeta-zero-free-region-product: log of zeta(sigma)^3 |zeta(sigma + it)|^4 |zeta(sigma + 2it)| for sigma = 1.05 and
-- 1 <= t <= 50, which is never negative; the zeros of zeta (from Hardy's Z) are marked below the axis.
-- Run from the repository root: lua tools/figures/zeta-zero-free-region-product.lua
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local sigma = 1.05
local z3 = 3 * math.log(N.zeta({ sigma, 0 })[1])
local P = N.frame { x0 = 0, x1 = 50, y0 = -1.2, y1 = 15, L = 24 }
local pts, lo = {}, math.huge
for i = 10, 500 do
  local t = i / 10
  local v = z3 + 4 * math.log(N.C.abs(N.zeta({ sigma, t }))) + math.log(N.C.abs(N.zeta({ sigma, 2 * t })))
  lo = math.min(lo, v)
  pts[#pts + 1] = { t, v }
end
P:axes({ { 0, '0' }, { 10, '10' }, { 20, '20' }, { 30, '30' }, { 40, '40' }, { 50, 't = 50' } }, { { 0, '0' }, { 5, '5' }, { 10, '10' }, { 15, '15' } }, 0)
P:curve(pts)
local zs, ticks = N.zeros(10, 50), {}
for _, g in ipairs(zs) do ticks[#ticks + 1] = string.format('<circle cx="%s" cy="%s" r="3"/>', N.f(P.X(g)), N.f(P.Y(-0.7))) end
P:add('<g class="dot">' .. table.concat(ticks) .. '</g>')
P:text(25, 2, 'σ = 1.05; dots: zeros of ζ', 'middle')
N.write('zeta-zero-free-region-product', P:svg(string.format('A graph for t from 1 to 50 of the logarithm of zeta of sigma cubed, times the size of zeta at sigma plus i t to the fourth, times the size of zeta at sigma plus 2 i t, with sigma equal to 1.05. The curve dips near the heights of the zeros of zeta, marked by dots below the axis, but its lowest value is about %.1f, never below 0.', lo)),
  string.format('The logarithm of ζ(σ)³ |ζ(σ + it)|⁴ |ζ(σ + 2it)| at σ = 1.05. It dips where a zero of zeta lies to the left (dots), but stays above 0: its lowest value here is %.1f.', lo))
