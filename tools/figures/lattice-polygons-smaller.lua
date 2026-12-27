-- The step "The sides become corners" of lean/explain/lattice-polygons.md: a regular octagon with its sides as arrows, and the same arrows
-- from one point. Their tips are the corners of a smaller octagon, in the same scale.
-- Run from the repository root: lua tools/figures/lattice-polygons-smaller.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local R, body, V, E = 66, {}, {}, {}
for k = 0, 7 do local t = -math.pi / 8 + k * math.pi / 4; V[k] = { R * math.cos(t), R * math.sin(t) } end
for k = 0, 7 do local a, b = V[k], V[(k + 1) % 8]; E[k] = { b[1] - a[1], b[2] - a[2] } end
local function arrow(cx, cy, a, d) local x, y = cx + a[1] + d[1], cy - a[2] - d[2]
  body[#body + 1] = ('<g class="arrow"><path d="%s"/><path d="%s"/></g>'):format(L.path({ { cx + a[1], cy - a[2] }, { x, y } }), L.head(x, y, d[1], -d[2], 7)) end
for k = 0, 7 do arrow(76, 78, V[k], E[k]) end
local ring = {}
for k = 0, 7 do ring[k + 1] = { 232 + E[k][1], 78 - E[k][2] } end
body[#body + 1] = '<g class="arrow dashed"><path d="' .. L.path(ring, true) .. '"/></g>'
for k = 0, 7 do arrow(232, 78, { 0, 0 }, E[k]) end
local side = math.sqrt((E[1][1] - E[0][1]) ^ 2 + (E[1][2] - E[0][2]) ^ 2)
local ratio = side / math.sqrt(E[0][1] ^ 2 + E[0][2] ^ 2)
assert(math.abs(ratio - 2 * math.sin(math.pi / 8)) < 1e-9 and L.n(ratio, 2) == '0.77')
body[#body + 1] = L.text(76, 170, 'the sides as arrows', 'middle'); body[#body + 1] = L.text(232, 170, 'from one point', 'middle')
L.write('lattice-polygons-smaller', 310, 180,
  'Left, a regular octagon whose eight sides are arrows. Right, the same eight arrows start at one point, and their tips, joined by dashed lines, are the corners of a smaller regular octagon.',
  body,
  'An octagon as an example. If the corners on the left are crossings, then each arrow goes a whole number of squares. So the corners on the right are crossings too. The new side is about 0.77 of the old one.')
