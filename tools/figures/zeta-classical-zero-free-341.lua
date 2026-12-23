-- zeta-classical-zero-free-341: 3 (-zeta'/zeta(sigma)) + 4 (-Re zeta'/zeta(sigma + it)) + (-Re zeta'/zeta(sigma + 2it))
-- for sigma = 1.1 and 0 <= t <= 45, never negative, against the three-times pole term 3/(sigma - 1).
-- Run from the repository root: lua tools/figures/zeta-classical-zero-free-341.lua
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local sigma = 1.1
local a = -N.logderiv({ sigma, 0 })[1]
local P = N.frame { x0 = 0, x1 = 45, y0 = 0, y1 = 80, L = 28 }
local pts, lo = {}, math.huge
for i = 0, 450 do
  local t = i / 10
  local v = 3 * a - 4 * N.logderiv({ sigma, t })[1] - N.logderiv({ sigma, 2 * t })[1]
  lo = math.min(lo, v)
  pts[#pts + 1] = { t, v }
end
P:axes({ { 0, '0' }, { 15, '15' }, { 30, '30' }, { 45, 't = 45' } }, { { 0, '0' }, { 3 * a, string.format('%.0f', 3 * a) }, { 80, '80' } })
P:hline(3 * a)
P:curve(pts)
P:text(30, 3 * a + 6, string.format('3 × (−ζ′/ζ(%.1f))', sigma), 'middle')
N.write('zeta-classical-zero-free-341', P:svg(string.format('A graph for t from 0 to 45 of 3 times minus zeta prime over zeta at 1.1, plus 4 times minus the real part at 1.1 plus i t, plus minus the real part at 1.1 plus 2 i t. It starts at 8 times the value at 1.1, falls, and wobbles around the dashed level of the first term alone, about %.0f, but never comes near 0: its lowest value is about %.1f.', 3 * a, lo)),
  string.format('The 3–4–1 combination at σ = 1.1. It never drops below 0 (here not below %.1f): the cosine inequality guarantees this for every σ > 1 and every t. The dashed line is the first term alone.', lo))
