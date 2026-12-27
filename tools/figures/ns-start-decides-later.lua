-- The step "It really happens" of lean/explain/ns-start-decides.md: how far two exact flows without friction are apart. They are the flows of
-- lean/LeanBoard/Stability/Test.lean: w = (0, sin(2 pi x)) and v = (a, sin(2 pi (x - a t))), for a = 1/4, 1/8 and 1/16.
-- Run from the repository root: lua tools/figures/ns-start-decides-later.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local pi = math.pi
local function v(a, x, t) return a, math.sin(2 * pi * (x - a * t)) end
local function dist(a, t)
  return L.simpson(function(x)
    local v1, v2 = v(a, x, t); local w1, w2 = v(0, x, t)
    return (v1 - w1) ^ 2 + (v2 - w2) ^ 2
  end, 0, 1, 400)
end
-- Euler's equation with pressure 0: v2_t + v1 v2_x = 0
for _, a in ipairs({ 1 / 4, 1 / 8, 1 / 16 }) do for i = 0, 10 do
  local x, t, h = i / 11, 0.3 * i, 1e-5
  local function f(X, s) return select(2, v(a, X, s)) end
  assert(math.abs((f(x, t + h) - f(x, t - h)) / (2 * h) + a * (f(x + h, t) - f(x - h, t)) / (2 * h)) < 1e-6)
end end
local body, at = {}, L.frame(0, 8, 0, 2.2, 34, 316, 24, 154)
body[#body + 1] = '<g class="arrow"><path d="M34 18 V154 H322"/></g>'
for _, k in ipairs({ 0, 2, 4, 8 }) do local x, y = at(k, 0); body[#body + 1] = L.text(x, y + 16, tostring(k), 'middle') end
do local x, y = at(6, 0); body[#body + 1] = L.text(x, y + 16, 'time', 'middle') end
for _, k in ipairs({ 1, 2 }) do local x, y = at(0, k); body[#body + 1] = L.text(x - 6, y + 4, tostring(k), 'end') end
for j, a in ipairs({ 1 / 4, 1 / 8, 1 / 16 }) do
  local last, p = 1 / (2 * a), {}
  assert(math.abs(dist(a, 0) - a * a) < 1e-9 and math.abs(dist(a, last) - a * a - 2) < 1e-9)   -- drift_shear_grows
  for i = 0, 60 do
    local t = last * i / 60
    local d = dist(a, t)
    assert(math.abs(d - (a * a + 1 - math.cos(2 * pi * a * t))) < 1e-9)
    assert(d <= a * a * math.exp(4 * pi * t) + 1e-9)                                           -- the theorem, with G = 2 pi
    p[#p + 1] = { at(t, d) }
  end
  body[#body + 1] = '<g class="arrow"><path d="' .. L.path(p) .. '"/></g>'
  local x, y = at(last, a * a + 2)
  body[#body + 1] = L.text(x, y - 5, 'a = 1/' .. L.n(1 / a), j == 3 and 'end' or 'middle')
end
L.write('ns-start-decides-later', 330, 176,
  'A graph with three rising curves over the time from 0 to 8. All begin near 0. The curve for a = 1/4 gets above 2 at the time 2, the one for 1/8 at the time 4, and the one for 1/16 at the time 8.',
  body,
  'The distance of two exact flows without friction, computed from their formulas. At the start they differ only by a slow drift a, so the distance is a². It gets above 2 every time, but later if the drift is slower. Each curve is drawn up to that time.')
