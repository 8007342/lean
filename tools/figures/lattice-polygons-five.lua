-- The step "Five sides" of lean/explain/lattice-polygons.md: the arrow before a side and the arrow after it add up to an arrow along the side.
-- Run from the repository root: lua tools/figures/lattice-polygons-five.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local V, E, body = {}, {}, {}
for k = 0, 4 do local t = -math.pi / 2 - math.pi / 5 + k * 2 * math.pi / 5; V[k] = { 68 * math.cos(t), 68 * math.sin(t) } end
for k = 0, 4 do local a, b = V[k], V[(k + 1) % 5]; E[k] = { b[1] - a[1], b[2] - a[2] } end
local W = { E[1][1] + E[4][1], E[1][2] + E[4][2] }
local c = 2 * math.cos(2 * math.pi / 5)
assert(math.abs(W[1] - c * E[0][1]) < 1e-9 and math.abs(W[2] - c * E[0][2]) < 1e-9 and L.n(c, 2) == '0.62')
local function arrow(x, y, d, dash) local X, Y = x + d[1], y - d[2]
  body[#body + 1] = ('<g class="arrow%s"><path d="%s"/>%s</g>'):format(dash and ' dashed' or '', L.path({ { x, y }, { X, Y } }), ('<path d="%s"/>'):format(L.head(X, Y, d[1], -d[2], 7))); return X, Y end
for k = 0, 4 do arrow(104 + V[k][1], 82 - V[k][2], E[k], not (k == 0 or k == 1 or k == 4)) end
body[#body + 1] = L.text(104, 156, 'side', 'middle'); body[#body + 1] = L.text(160, 114, 'after', 'start'); body[#body + 1] = L.text(50, 114, 'before', 'end')
-- right: the arrow after, then the arrow before, and their sum
local x0, y0 = 228, 116
local x, y = arrow(x0, y0, E[1]); arrow(x, y, E[4])
local sx, sy = arrow(x0, y0, W)
body[#body + 1] = L.text((x0 + sx) / 2, sy + 20, 'the sum', 'middle')
arrow(228, 146, E[0])
body[#body + 1] = L.text(268, 166, 'the side', 'middle')
L.write('lattice-polygons-five', 320, 176,
  'Left, a regular pentagon with its sides as arrows; one side, the arrow before it and the arrow after it are drawn in full. Right, the arrow after and the arrow before are put one behind the other. The way from start to end points along the side and is shorter.',
  body,
  'Go along the arrow after the side, and then along the arrow before it. In all you have gone along the side, but only 0.62 of its length. If the arrows are whole, so is the sum.')
