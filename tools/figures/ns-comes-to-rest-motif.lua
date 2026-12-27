-- The small picture of "Left alone, a flow with friction comes to rest" (lean/motifs/fading-layers.svg): the speed of the sliding layers
-- of RestTest.lean, e^(-4 pi^2 nu t) sin(2 pi x), at four times. From one to the next the squared speed falls to a quarter.
-- Run from the repository root: lua tools/figures/ns-comes-to-rest-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local nu = 1
local step = math.log(2) / (4 * math.pi ^ 2 * nu)
local function v(x, t) return math.exp(-4 * math.pi ^ 2 * nu * t) * math.sin(2 * math.pi * x) end
assert(math.abs(v(0.25, step) ^ 2 - 1 / 4) < 1e-12)
local at = L.frame(0, 1, -1, 1, 14, 146, 12, 88)
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }
for k = 3, 0, -1 do
  local p = {}
  for j = 0, 48 do p[#p + 1] = { at(j / 48, v(j / 48, k * step)) } end
  out[#out + 1] = ('<path class="%s" d="%s"/>'):format(k == 0 and 'sa' or 'si', L.path(p))
end
local x0, y0 = at(0, 0); local x1 = at(1, 0)
out[#out + 1] = ('<path class="si" d="%s" stroke-dasharray="3 4"/>'):format(L.path({ { x0, y0 }, { x1, y0 } }))
out[#out + 1] = '</svg>'
local w = assert(io.open('lean/motifs/fading-layers.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
