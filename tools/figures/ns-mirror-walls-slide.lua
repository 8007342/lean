-- The step "The wall lets the fluid slide" of lean/explain/ns-mirror-walls.md. Left: the speed along the mirror wall x = 0 in the flow of
-- ns-mirror-walls-cells.lua, at the height y = 3/4, where it is cos 2 pi x. Right: a sketch of a wall to which a fluid sticks.
-- Run from the repository root: lua tools/figures/ns-mirror-walls-slide.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local pi = math.pi
local function slide(x) return -math.cos(2 * pi * x) * math.sin(2 * pi * 0.75) end
local function stick(x) return 1 - (1 - 4 * x) ^ 2 end
local h = 1e-5
assert(math.abs(slide(h) - slide(-h)) / (2 * h) < 1e-9 and slide(0) == 1 and stick(0) == 0)
local body = {}
local function panel(X, name, f, last)
  local at = L.frame(0, 0.25, 0, 1, X, X + 125, 40, 130)
  body[#body + 1] = L.text(X, 17, name)
  body[#body + 1] = '<g class="arrow"><path d="M' .. X .. ' 26 V138 M' .. X - 4 .. ' 26 V138"/></g>'
  body[#body + 1] = '<g class="arrow dashed"><path d="M' .. X .. ' 130 H' .. X + 125 .. '"/></g>'
  local p = {}
  for i = 0, 50 do p[#p + 1] = { at(i / 200, f(i / 200)) } end
  body[#body + 1] = '<g class="arrow"><path d="' .. L.path(p) .. '"/></g>'
  for i = 0, 5 do
    local x = 0.02 + i * 0.04
    local px, py = at(x, f(x))
    if 130 - py > 9 then
      body[#body + 1] = '<g class="arrow"><path d="M' .. L.n(px) .. ' 130 V' .. L.n(py) .. ' ' .. L.head(px, py, 0, -1, 5) .. '"/></g>'
    end
  end
  body[#body + 1] = L.text(X + 125, 154, last, 'end')
end
panel(20, 'a mirror wall', slide, 'away from the wall')
panel(190, 'a wall that brakes', stick, 'away from the wall')
L.write('ns-mirror-walls-slide', 330, 162,
  'Two walls with arrows for the speed along them. At the mirror wall the arrows are longest right beside the wall. At a wall that brakes they shrink to nothing at the wall.',
  body,
  'Speed along a wall. Left: beside the mirror wall of the whirls above, computed. It is greatest at the wall, and level there. Right: a sketch, not computed from a flow. There the fluid sticks to the wall, so its speed at the wall is 0.')
