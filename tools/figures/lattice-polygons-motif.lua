-- The small picture of "Only squares live on graph paper" (lean/motifs/shrinking-octagons.svg): a regular octagon, and the smaller ones that
-- one gets when the sides, as arrows, start at one point (the descent of no_edges_ge_seven). All have the same centre here.
-- Run from the repository root: lua tools/figures/lattice-polygons-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local P, out = {}, { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }
for k = 0, 7 do local t = math.pi / 8 + k * math.pi / 4; P[k + 1] = { 45 * math.cos(t), 45 * math.sin(t) } end
for step = 1, 7 do
  local q = {}
  for k = 1, 8 do q[k] = { 80 + P[k][1], 50 - P[k][2] } end
  out[#out + 1] = ('<path class="%s" d="%s"/>'):format(step == 1 and 'si' or step == 7 and 'ft' or 'sa', L.path(q, true))
  local N = {}
  for k = 1, 8 do local a, b = P[k], P[k % 8 + 1]; N[k] = { b[1] - a[1], b[2] - a[2] } end
  assert(math.abs(math.sqrt((N[1][1] ^ 2 + N[1][2] ^ 2) / (P[1][1] ^ 2 + P[1][2] ^ 2)) - 2 * math.sin(math.pi / 8)) < 1e-9)
  P = N
end
out[#out + 1] = '</svg>'
local w = assert(io.open('lean/motifs/shrinking-octagons.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
