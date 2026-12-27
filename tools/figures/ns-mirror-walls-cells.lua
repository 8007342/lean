-- The step "One mirror makes two walls" of lean/explain/ns-mirror-walls.md: the plane flow
-- (sin 2 pi x cos 2 pi y, -cos 2 pi x sin 2 pi y), called Taylor-Green flow, with the walls x = 0 and x = 1/2.
-- It is taylorGreen in lean/LeanBoard/Mirror/Test.lean at the time 0. The water moves along the lines sin 2 pi x sin 2 pi y = level.
-- Run from the repository root: lua tools/figures/ns-mirror-walls-cells.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local pi = math.pi
local function s(x) return math.sin(2 * pi * x) end
local function c(x) return math.cos(2 * pi * x) end
local function vel(x, y) return s(x) * c(y), -c(x) * s(y) end
for i = 0, 12 do for j = 0, 12 do
  local x, y = i / 13 - 0.4, j / 13
  local u, w = vel(x, y); local mu, mw = vel(-x, y)
  assert(math.abs(mu + u) < 1e-12 and math.abs(mw - w) < 1e-12) -- its own mirror picture
  for _, wall in ipairs({ -0.5, 0, 0.5, 1 }) do assert(math.abs(vel(wall, y)) < 1e-12) end
end end
local at = L.frame(-0.5, 1, 0, 1, 15, 315, 28, 228)
local body = {}
for a = 0, 2 do for b = 0, 1 do
  local cx, cy = -0.25 + a / 2, 0.25 + b / 2
  for _, level in ipairs({ 0.12, 0.45, 0.8 }) do
    local p = {}
    for i = 0, 72 do
      local th = 2 * pi * i / 72
      local lo, hi = 0, 0.25 / math.max(math.abs(math.cos(th)), math.abs(math.sin(th)))
      for _ = 1, 50 do
        local m = (lo + hi) / 2
        if math.abs(s(cx + m * math.cos(th)) * s(cy + m * math.sin(th))) > level then lo = m else hi = m end
      end
      local x, y = cx + lo * math.cos(th), cy + lo * math.sin(th)
      assert(math.abs(math.abs(s(x) * s(y)) - level) < 1e-9)
      p[#p + 1] = { at(x, y) }
    end
    local d = L.path(p, true)
    if level == 0.45 then
      -- an arrowhead on the left and on the right of the whirl, in the direction of the velocity
      for _, i in ipairs({ 1, 37 }) do
        local th = 2 * pi * (i - 1) / 72
        local r = math.abs(p[1][1] - at(cx, cy)) / 200
        local _, w = vel(cx + r * math.cos(th), cy)
        d = d .. ' ' .. L.head(p[i][1], p[i][2] - (w > 0 and 3 or -3), 0, w > 0 and -1 or 1, 7)
      end
    end
    body[#body + 1] = '<g class="arrow"><path d="' .. d .. '"/></g>'
  end
end end
local function wall(x, name, cls)
  local X = at(x, 0)
  body[#body + 1] = ('<g class="arrow%s"><path d="M%s 22 V234"/></g>'):format(cls, L.n(X))
  body[#body + 1] = L.text(X, 15, name, 'middle')
end
wall(0, '0', ''); wall(0.5, '1/2', '')
wall(-0.5, '-1/2', ' dashed'); wall(1, '1', ' dashed')
L.write('ns-mirror-walls-cells', 330, 240,
  'Six whirls in two rows of three. Upright lines at 0 and 1/2, and dashed ones at -1/2 and 1, stand between them. Neighbours turn opposite ways. No line of flow crosses an upright line.',
  body,
  'An exact flow in the plane, computed from its formula at the time 0. The water goes round along the curves. The full upright lines are the two walls, at 0 and at 1/2. The dashed ones are the same two walls, one period away.')
