-- The step "How the spin grows" of lean/explain/ns-spin-grows-smooth.md: where the flow v = (sin 2 pi y, 0, sin 2 pi (x - t sin 2 pi y)) rises
-- and where it sinks, at the times 0, 1 and 2, seen from above. The border lines are x = t sin(2 pi y) + k/2.
-- Run from the repository root: lua tools/figures/ns-spin-grows-smooth-stripes.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local pi = math.pi
local function rise(x, y, t) return math.sin(2 * pi * (x - t * math.sin(2 * pi * y))) end
-- it is carried by the layers: w_t + sin(2 pi y) w_x = 0
for i = 1, 9 do for j = 1, 9 do
  local x, y, t, h = i / 10, j / 11, 0.3 * i, 1e-5
  local a = (rise(x, y, t + h) - rise(x, y, t - h)) / (2 * h) + math.sin(2 * pi * y) * (rise(x + h, y, t) - rise(x - h, y, t)) / (2 * h)
  assert(math.abs(a) < 1e-5)
end end
local body = {}
for n = 0, 2 do
  local X, t = 14 + n * 104, n
  local at = L.frame(0, 1, 0, 1, X, X + 94, 26, 120)
  body[#body + 1] = L.text(X, 17, 'time ' .. t)
  local count = 0
  for k = -6, 8 do
    local p, px, py = {}, nil, nil
    local function flush() if #p > 1 then body[#body + 1] = '<g class="arrow"><path d="' .. L.path(p) .. '"/></g>'; count = count + 1 end; p = {} end
    for i = 0, 240 do
      local y = i / 240; local x = t * math.sin(2 * pi * y) + k / 2
      assert(math.abs(rise(x, y, t)) < 1e-9)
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
  assert(count > 0)
  body[#body + 1] = '<g class="arrow"><path d="M' .. X .. ' 26 H' .. X + 94 .. ' V120 H' .. X .. ' Z"/></g>'
end
L.write('ns-spin-grows-smooth-stripes', 330, 130,
  'Three squares, seen from above, with border lines between rising and sinking water. At the time 0 the lines are straight and far apart. At the times 1 and 2 they are bent into waves and lie closer and closer together.',
  body,
  'One box from above, at the times 0, 1 and 2. On the lines the water neither rises nor sinks. On one side of a line it rises, on the other it sinks. The layers slide and pull the stripes thin. Computed from the formula.')
