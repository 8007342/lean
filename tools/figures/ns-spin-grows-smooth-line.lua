-- The step "Growth is not breakdown" of lean/explain/ns-spin-grows-smooth.md: the greatest spin of the flow over time, with the two bounds of the
-- theorem, beside a made-up curve that gets infinite at a finite time. Heights are in units of 4 pi^2.
-- Run from the repository root: lua tools/figures/ns-spin-grows-smooth-line.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local pi = math.pi
-- the spin written out (stretch_curl in lean/LeanBoard/HeightIndep/SpinGrows.lean)
local function spin(x, y, t)
  local a, b = math.cos(2 * pi * (x - t * math.sin(2 * pi * y))), math.cos(2 * pi * y)
  return math.sqrt((4 * pi ^ 2 * t * a * b) ^ 2 + (2 * pi * a) ^ 2 + (2 * pi * b) ^ 2)
end
local function greatest(t)
  local m = 0
  for i = 0, 40 do for j = 0, 40 do m = math.max(m, spin(i / 40, j / 40, t)) end end
  return m / (4 * pi ^ 2)
end
local body = {}
local function axes(X, W, name)
  body[#body + 1] = '<g class="arrow"><path d="M' .. X .. ' 28 V150 H' .. X + W .. '"/></g>'
  body[#body + 1] = L.text(X, 17, name) .. L.text(X + W, 166, 'time', 'end')
end
local function curve(at, f, a, b, cls)
  local p = {}
  for i = 0, 60 do local t = a + (b - a) * i / 60; p[#p + 1] = { at(t, f(t)) } end
  body[#body + 1] = '<g class="' .. cls .. '"><path d="' .. L.path(p) .. '"/></g>'
end
axes(16, 140, 'this flow')
local at = L.frame(0, 4, 0, 5, 16, 150, 30, 150)
for i = 0, 40 do
  local t = i / 10; local g = greatest(t)
  assert(g >= t and g <= t + 1 and math.abs(g - math.sqrt(t * t + 1 / (2 * pi * pi))) < 1e-9)
end
curve(at, greatest, 0, 4, 'arrow')
curve(at, function(t) return t end, 0, 4, 'arrow dashed')
curve(at, function(t) return t + 1 end, 0, 4, 'arrow dashed')
axes(184, 132, 'a breakdown')
local at2 = L.frame(0, 4, 0, 5, 184, 310, 30, 150)
local stop = 3
curve(at2, function(t) return 0.9 / (stop - t) end, 0, stop - 0.9 / 5, 'arrow')
local x, y = at2(stop, 0)
body[#body + 1] = '<g class="arrow dashed"><path d="M' .. L.n(x) .. ' 30 V' .. L.n(y) .. '"/></g>' .. L.text(x, 166, 'T', 'middle')
L.write('ns-spin-grows-smooth-line', 330, 174,
  'Two graphs of the greatest spin over time. On the left it rises almost like a straight line, between two dashed straight lines. On the right a curve bends upwards and has no value at a time T, marked by a dashed line.',
  body,
  'Left: the greatest spin of this flow, computed, between the two bounds of the theorem (dashed). It has a value at every time. Right: a sketch, not a flow. There the spin has no bound before the finite time T.')
