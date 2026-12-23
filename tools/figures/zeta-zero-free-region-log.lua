-- zeta-zero-free-region-log: |zeta(sigma + it)| on the curve sigma = 1 - 1/(4 log t), for 3 <= t <= 100, beside log t.
-- Run from the repository root: lua tools/figures/zeta-zero-free-region-log.lua
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local P = N.frame { x0 = 3, x1 = 100, y0 = 0, y1 = 5, L = 24 }
local pts, lg, hi = {}, {}, 0
for i = 0, 970 do
  local t = 3 + i / 10
  local v = N.C.abs(N.zeta({ 1 - 1 / (4 * math.log(t)), t }))
  hi = math.max(hi, v)
  pts[#pts + 1] = { t, v }
  if i % 10 == 0 then lg[#lg + 1] = { t, math.log(t) } end
end
P:axes({ { 3, '3' }, { 25, '25' }, { 50, '50' }, { 75, '75' }, { 100, 't = 100' } }, { { 0, '0' }, { 1, '1' }, { 2, '2' }, { 3, '3' }, { 4, '4' }, { 5, '5' } })
P:curve(lg, 'arrow dashed')
P:curve(pts)
P:text(60, 4.4, 'log t (dashed)', 'middle')
N.write('zeta-zero-free-region-log', P:svg(string.format('A graph for t from 3 to 100 of the size of zeta at sigma plus i t, with sigma equal to 1 minus 1 over 4 log t, just left of the line of real part 1. The curve rises and falls between 0 and about %.1f, while a dashed curve log t climbs slowly from 1.1 to 4.6.', hi)),
  string.format('|ζ(σ + it)| with σ = 1 − 1/(4 log t), a little to the left of the line, for t up to 100. It stays below %.1f here; the proof shows it is at most a constant times log t, drawn dashed for comparison.', hi))
