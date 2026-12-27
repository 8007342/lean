-- The small picture of "In the plane, the greatest spin never grows" (lean/motifs/hottest-spot-cools.svg): a bump of spin that friction
-- spreads out while the flow carries it to the right, at three times. Heat kernel in the plane: height 1/s, squared width s.
-- Run from the repository root: lua tools/figures/ns-plane-max-spin-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local function bump(x, s) return math.exp(-x * x / s) / s end
local at = L.frame(0, 10, 0, 1, 10, 150, 14, 86)
local out, last = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">', '<path class="sl" d="M10 86 H150"/>', '<path class="si" d="M10 14 H150" stroke-dasharray="3 4"/>' }, 2
for k, c in ipairs({ { 1.6, 1 }, { 4.2, 1.6 }, { 7.3, 2.6 } }) do
  local p, top, r = {}, 0, 2.2 * math.sqrt(c[2])
  for i = 0, 40 do
    local x = c[1] - r + 2 * r * i / 40; local y = bump(x - c[1], c[2])
    if x >= 0 and x <= 10 then p[#p + 1] = { at(x, y) } end
    top = math.max(top, y)
  end
  assert(top <= 1 and top < last); last = top
  out[#out + 1] = ('<path class="%s" d="%s"/>'):format(k == 1 and 'sa' or 'si', L.path(p))
  local x, y = at(c[1], top); out[#out + 1] = ('<circle class="ft" cx="%s" cy="%s" r="3"/>'):format(L.n(x), L.n(y))
end
out[#out + 1] = '</svg>'
local w = assert(io.open('lean/motifs/hottest-spot-cools.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
