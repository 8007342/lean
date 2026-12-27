-- The step "The velocity has to turn as well" of lean/explain/ns-film-backwards.md: a film of an exact flow without friction, forwards and
-- backwards. It is `drift` of LeanBoard/PlaneSpin/Attack.lean: v = (sin(2 pi (y - t)), 1), filmed from the time 0 to T = 1/4.
-- Backwards it is -v(y, T - t). Run from the repository root: lua tools/figures/ns-film-backwards-strips.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local pi, T = math.pi, 0.25
local function v(y, t) return math.sin(2 * pi * (y - t)), 1 end
local function back(y, t) local a, b = v(y, T - t); return -a, -b end
local function unturned(y, t) return v(y, T - t) end
-- the first part of Euler's equation, with pressure 0 and nothing depending on x: v1_t + v2 v1_y = 0
local function miss(w)
  local worst, h = 0, 1e-5
  for i = 0, 20 do for k = 1, 4 do
    local y, t = i / 20, k * T / 5
    local wt = ((w(y, t + h)) - (w(y, t - h))) / (2 * h)
    local wy = ((w(y + h, t)) - (w(y - h, t))) / (2 * h)
    worst = math.max(worst, math.abs(wt + select(2, w(y, t)) * wy))
  end end
  return worst
end
assert(miss(v) < 1e-6 and miss(back) < 1e-6)
assert(miss(unturned) > 12)   -- forgetting to turn the velocity: off by 4 pi at the worst place

local body = {}
local function strip(w, top, name)
  for k = 0, 2 do
    local t = k * T / 2
    local at = L.frame(0, 1, -1, 1, 26 + k * 98, 112 + k * 98, top, top + 62)
    local x0, y0 = at(0, 1); local x1, y1 = at(1, -1); local _, mid = at(0, 0)
    body[#body + 1] = '<g class="arrow"><path d="M' .. L.n(x0) .. ' ' .. L.n(y0) .. ' H' .. L.n(x1) .. ' V' .. L.n(y1) .. ' H' .. L.n(x0) .. ' Z"/></g>'
    body[#body + 1] = '<g class="arrow dashed"><path d="M' .. L.n(x0) .. ' ' .. L.n(mid) .. ' H' .. L.n(x1) .. '"/></g>'
    local p = {}
    for i = 0, 60 do p[#p + 1] = { at(i / 60, 0.8 * (w(i / 60, t))) } end
    body[#body + 1] = '<g class="arrow"><path d="' .. L.path(p) .. '"/></g>'
    -- the way in which the pattern is carried
    local dir = select(2, w(0, t)); local cx = (x0 + x1) / 2
    body[#body + 1] = '<g class="arrow"><path d="M' .. L.n(cx - 12 * dir) .. ' ' .. L.n(top + 74) .. ' H' .. L.n(cx + 12 * dir) .. ' ' .. L.head(cx + 12 * dir, top + 74, dir, 0) .. '"/></g>'
  end
  body[#body + 1] = L.text(26, top - 7, name)
end
strip(v, 22, 'the film')
strip(back, 128, 'run backwards')
L.write('ns-film-backwards-strips', 330, 212,
  'Two strips with three pictures each. Above, a wave of velocities moves to the right. Below, the same pictures come in the opposite order, each wave is turned upside down, and it moves to the left.',
  body,
  'An exact flow without friction, computed from its formula. Each picture shows the velocity along the layers, at the times 0, 1/8 and 1/4. The arrow shows where the wind carries the pattern. Both films obey the equations.')
