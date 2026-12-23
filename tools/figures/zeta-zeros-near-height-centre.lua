-- zeta-zeros-near-height-centre: |zeta(2 + it)| for 0 <= t <= 60, between 2 - pi^2/6 and pi^2/6, and the 1/3 of
-- the proof. Run from the repository root: lua tools/figures/zeta-zeros-near-height-centre.lua
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local P = N.frame { x0 = 0, x1 = 60, y0 = 0, y1 = 1.8, L = 34 }
local z2 = math.pi ^ 2 / 6
P:add(string.format('<rect class="s1" x="%s" y="%s" width="%s" height="%s"/>', N.f(P.X(0)), N.f(P.Y(z2)), N.f(P.X(60) - P.X(0)), N.f(P.Y(2 - z2) - P.Y(z2))))
local pts, lo = {}, math.huge
for i = 0, 600 do
  local t = i / 10
  local v = N.C.abs(N.zeta({ 2, t }))
  lo = math.min(lo, v)
  pts[#pts + 1] = { t, v }
end
P:axes({ { 0, '0' }, { 20, '20' }, { 40, '40' }, { 60, 't = 60' } }, { { 1 / 3, '⅓' }, { 1, '1' }, { z2, '1.64' } })
P:hline(1 / 3)
P:curve(pts)
P:text(30, 0.12, 'the proof needs |ζ| ≥ ⅓', 'middle')
N.write('zeta-zeros-near-height-centre', P:svg(string.format('A graph of the size of zeta at 2 plus i t, for t from 0 to 60. It wanders between about %.2f and 1.64 and never leaves a shaded band from 2 minus pi squared over 6 to pi squared over 6. A dashed line at one third lies below the whole band.', lo)),
  string.format('|ζ(2 + it)| for t up to 60. The series bound keeps it in the shaded band 1 ± (π²/6 − 1), so it never comes near the dashed line at ⅓; its lowest value here is %.2f.', lo))
