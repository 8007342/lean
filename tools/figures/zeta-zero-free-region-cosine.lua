-- zeta-zero-free-region-cosine: 3 + 4 cos x + cos 2x = 2 (1 + cos x)^2 for 0 <= x <= 2 pi; it touches 0 only at pi.
-- Run from the repository root: lua tools/figures/zeta-zero-free-region-cosine.lua
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local P = N.frame { x0 = 0, x1 = 2 * math.pi, y0 = 0, y1 = 8, L = 24, H = 160 }
local pts, maxdiff = {}, 0
local area = { { 0, 0 } }
for i = 0, 200 do
  local x = 2 * math.pi * i / 200
  local v = 3 + 4 * math.cos(x) + math.cos(2 * x)
  maxdiff = math.max(maxdiff, math.abs(v - 2 * (1 + math.cos(x)) ^ 2))
  pts[#pts + 1] = { x, v }
  area[#area + 1] = { x, v }
end
assert(maxdiff < 1e-12)
area[#area + 1] = { 2 * math.pi, 0 }
P:add('<path class="s3" d="' .. P:d(area) .. ' Z"/>')
P:axes({ { 0, '0' }, { math.pi / 2, 'π/2' }, { math.pi, 'π' }, { 3 * math.pi / 2, '3π/2' }, { 2 * math.pi, '2π' } }, { { 0, '0' }, { 4, '4' }, { 8, '8' } })
P:curve(pts)
P:text(math.pi, 6.5, '3 + 4 cos θ + cos 2θ', 'middle')
N.write('zeta-zero-free-region-cosine', P:svg('A graph of 3 plus 4 cos theta plus cos 2 theta for theta from 0 to 2 pi. It starts at 8, falls to touch 0 at theta equal to pi without going below, and rises back to 8. The area under it is shaded.'),
  'The curve 3 + 4 cos θ + cos 2θ = 2(1 + cos θ)² over one turn. It touches zero at θ = π but never goes below, and that is all the proof needs.')
