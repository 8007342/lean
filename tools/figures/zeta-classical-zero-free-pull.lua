-- zeta-classical-zero-free-pull: -Re zeta'/zeta(sigma + it) for sigma = 1.1 and 0 <= t <= 45. The pole at 1 makes it
-- large near t = 0; it dips at the heights of the zeros (dots, from Hardy's Z). Run from the repository root.
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local sigma = 1.1
local P = N.frame { x0 = 0, x1 = 45, y0 = -2, y1 = 10, L = 24 }
local pts, lo = {}, math.huge
for i = 0, 450 do
  local t = i / 10
  local v = -N.logderiv({ sigma, t })[1]
  lo = math.min(lo, v)
  pts[#pts + 1] = { t, v }
end
P:axes({ { 0, '0' }, { 15, '15' }, { 30, '30' }, { 45, 't = 45' } }, { { 0, '0' }, { 5, '5' }, { 10, '10' } }, 0)
P:curve(pts)
local zs, d = N.zeros(10, 45), {}
for _, g in ipairs(zs) do d[#d + 1] = string.format('<circle cx="%s" cy="%s" r="3"/>', N.f(P.X(g)), N.f(P.Y(-1.6))) end
P:add('<g class="dot">' .. table.concat(d) .. '</g>')
P:text(4, 8.6, 'pole at 1: up', 'start')
P:text(26, 5, 'zeros (dots): down', 'middle')
N.write('zeta-classical-zero-free-pull', P:svg(string.format('A graph of minus the real part of zeta prime over zeta at 1.1 plus i t, for t from 0 to 45. It starts near 9.4 because of the pole at 1, falls quickly, and then wobbles, dipping to about %.1f near the heights of the zeros of zeta, which are marked by dots below the axis.', lo)),
  string.format('−Re ζ′/ζ(1.1 + it) for t up to 45. The pole at 1 pushes it up near t = 0, and each zero of zeta pulls it down near its height (dots); the lowest value here is %.1f.', lo))
