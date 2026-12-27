-- The small picture of "Without friction, the film of a flow can run backwards" (lean/motifs/film-both-ways.svg): a strip of film with a wave
-- sin(2 pi (y - t)) at three times, and an arrow in each direction. Run from the repository root: lua tools/figures/ns-film-backwards-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">', '<path class="sl" d="M8 24 H152 V76 H8 Z M56 24 V76 M104 24 V76"/>' }
for k = 0, 2 do
  local at, p = L.frame(0, 1, -1, 1, 12 + 48 * k, 52 + 48 * k, 34, 66), {}
  for i = 0, 40 do p[#p + 1] = { at(i / 40, math.sin(2 * math.pi * (i / 40 - k / 8))) } end
  out[#out + 1] = ('<path class="%s" d="%s"/>'):format(k == 1 and 'sa' or 'si', L.path(p))
end
out[#out + 1] = '<path class="si" d="M58 12 H102 ' .. L.head(102, 12, 1, 0) .. ' M102 88 H58 ' .. L.head(58, 88, -1, 0) .. '"/>'
for k = 0, 11 do for _, y in ipairs({ 28, 72 }) do out[#out + 1] = ('<circle class="ft" cx="%s" cy="%s" r="1.3"/>'):format(L.n(14 + 12 * k), y) end end
out[#out + 1] = '</svg>'
local w = assert(io.open('lean/motifs/film-both-ways.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
