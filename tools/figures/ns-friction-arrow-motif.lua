-- The small picture of "With friction, only a steady wind runs both ways" (lean/motifs/one-way-film.svg): three pictures of a film, in which a
-- wave gets flatter by the factor e^(-1) from one to the next, and one arrow. Run from the repository root: lua tools/figures/ns-friction-arrow-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">', '<path class="sl" d="M8 20 H152 V72 H8 Z M56 20 V72 M104 20 V72"/>' }
for k = 0, 2 do
  local at, p = L.frame(0, 1, -1, 1, 12 + 48 * k, 52 + 48 * k, 28, 64), {}
  for i = 0, 40 do p[#p + 1] = { at(i / 40, math.exp(-k) * math.sin(2 * math.pi * i / 40)) } end
  out[#out + 1] = ('<path class="%s" d="%s"/>'):format(k == 0 and 'sa' or 'si', L.path(p))
end
out[#out + 1] = '<path class="sa" d="M40 86 H120 ' .. L.head(120, 86, 1, 0, 8) .. '"/>'
out[#out + 1] = '</svg>'
local w = assert(io.open('lean/motifs/one-way-film.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
