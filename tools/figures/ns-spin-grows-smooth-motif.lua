-- The small picture of "Spin can grow without end, and still nothing breaks" (lean/motifs/thinner-stripes.svg): the lines on which the flow
-- (sin 2 pi y, 0, sin 2 pi (x - t sin 2 pi y)) neither rises nor sinks, at the times 0 and 1. They are x = t sin(2 pi y) + k/2.
-- Run from the repository root: lua tools/figures/ns-spin-grows-smooth-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }
local function panel(X, t, cls)
  local at = L.frame(0, 1, 0, 1, X, X + 60, 18, 82)
  for k = -4, 5 do
    local p, px, py = {}, nil, nil
    local function flush() if #p > 1 then out[#out + 1] = ('<path class="%s" d="%s"/>'):format(cls, L.path(p)) end; p = {} end
    for i = 0, 60 do
      local y = i / 60; local x = t * math.sin(2 * math.pi * y) + k / 2
      -- where the line leaves the box, end it on the edge
      local inside = x >= 0 and x <= 1
      if px and inside ~= (px >= 0 and px <= 1) then
        local edge = ((inside and px or x) < 0) and 0 or 1
        local yy = py + (edge - px) / (x - px) * (y - py)
        p[#p + 1] = { at(edge, yy) }
      end
      if inside then p[#p + 1] = { at(x, y) } else flush() end
      px, py = x, y
    end
    flush()
  end
  out[#out + 1] = ('<path class="sl" d="M%d 18 H%d V82 H%d Z"/>'):format(X, X + 60, X)
end
panel(12, 0, 'si'); panel(88, 1, 'sa')
out[#out + 1] = '</svg>'
local w = assert(io.open('lean/motifs/thinner-stripes.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
