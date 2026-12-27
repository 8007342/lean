-- The small picture of "Nearby starts stay near, for a while" (lean/motifs/near-for-a-while.svg): two waves whose shift grows like e^(3s) from left
-- to right. Run from the repository root: lua tools/figures/ns-start-decides-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local at = L.frame(0, 1, -1, 1, 12, 148, 18, 82)
local function wave(sign)
  local p = {}
  for i = 0, 80 do local s = i / 80; p[#p + 1] = { at(s, 0.55 * math.sin(4.2 * s) + sign * 0.02 * math.exp(3 * s)) } end
  return L.path(p)
end
local x, y = at(0, 0)
local w = assert(io.open('lean/motifs/near-for-a-while.svg', 'w'))
w:write('<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">\n<path class="sa" d="', wave(1), '"/>\n<path class="si" d="', wave(-1),
  '"/>\n<circle class="ft" cx="', L.n(x), '" cy="', L.n(y), '" r="5"/>\n</svg>\n'); w:close()
