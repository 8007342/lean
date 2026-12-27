-- The small picture of "A mirror symmetry stays, and the mirror is a wall" (lean/motifs/mirror-walls.svg): two whirls on each side of a wall.
-- The curves are sin 2 pi x sin 2 pi y = level, the lines of flow of taylorGreen in lean/LeanBoard/Mirror/Test.lean.
-- Run from the repository root: lua tools/figures/ns-mirror-walls-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local pi = math.pi
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }
for _, side in ipairs({ -1, 1 }) do
  for _, level in ipairs({ 0.15, 0.5, 0.85 }) do
    local p = {}
    for i = 0, 60 do
      local th = 2 * pi * i / 60
      local lo, hi = 0, 0.25 / math.max(math.abs(math.cos(th)), math.abs(math.sin(th)))
      for _ = 1, 40 do
        local m = (lo + hi) / 2
        if math.cos(2 * pi * m * math.cos(th)) * math.cos(2 * pi * m * math.sin(th)) > level then lo = m else hi = m end
      end
      p[#p + 1] = { 80 + side * (36 + lo * math.cos(th) * 144), 50 - lo * math.sin(th) * 144 }
    end
    local d = L.path(p, true)
    if level == 0.5 then d = d .. ' ' .. L.head(p[31][1], p[31][2] - 3, 0, -1, 7) .. ' ' .. L.head(p[1][1], p[1][2] + 3, 0, 1, 7) end
    out[#out + 1] = ('<path class="%s" d="%s"/>'):format(side < 0 and 'si' or 'sa', d)
  end
end
out[#out + 1] = '<path class="sl" d="M80 8 V92"/>'
out[#out + 1] = '</svg>'
local w = assert(io.open('lean/motifs/mirror-walls.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
