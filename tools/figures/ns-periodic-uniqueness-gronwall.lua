-- The step "No energy to start with, none later" of lean/explain/ns-periodic-uniqueness.md: Gronwall's inequality.
-- With M = 1, the bounds E(0) e^(2Mt) are computed by solving B' = 2MB step by step. A sample energy with E' <= 2ME,
-- E(t) = 0.4 e^(2t) / (1 + t^2), is checked against the inequality and drawn below its bound.
-- Run from the repository root: lua tools/figures/ns-periodic-uniqueness-gronwall.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local M, T = 1, 1

local to = L.frame(0, T, 0, 3.2, 40, 250, 16, 150)
local body = {}
local ox, oy = to(0, 0)
local ex = to(T, 0)
body[#body + 1] = '<g class="arrow"><path d="' .. L.path({ { ox, 14 }, { ox, oy }, { ex + 10, oy } }) .. '"/>'

-- the sample energy, and a check that E' <= 2ME along it
local function E(t) return 0.4 * math.exp(2 * t) / (1 + t * t) end
for i = 0, 1000 do
  local t, h = T * i / 1000, 1e-6
  local d = (E(t + h) - E(math.max(t - h, 0))) / (t > 0 and 2 * h or h)
  assert(d <= 2 * M * E(t) + 1e-6, 'the sample energy breaks the inequality')
end
local pts = {}
for i = 0, 100 do local t = T * i / 100; pts[#pts + 1] = { to(t, E(t)) } end
body[#body + 1] = '<path d="' .. L.path(pts) .. '"/>'
-- the start E(0) = 0: the energy, and its bound, are 0 for all time
body[#body + 1] = '<path d="' .. L.path({ { ox, oy - 1.5 }, { ex, oy - 1.5 } }) .. '"/></g>'

local bounds, labels = {}, {}
for _, E0 in ipairs({ 0.4, 0.12, 0.03 }) do
  local b, t, h, line = E0, 0, 1e-3, { { to(0, E0) } }
  while t < T - 1e-9 do
    b = L.rk4(function(_, y) return 2 * M * y end, t, b, h)
    t = t + h
    if math.floor(t / h + 0.5) % 10 == 0 then line[#line + 1] = { to(t, b) } end
  end
  assert(math.abs(b - E0 * math.exp(2 * M * T)) < 1e-9)
  bounds[#bounds + 1] = '<path d="' .. L.path(line) .. '"/>'
  local X, Y = to(T, b)
  labels[#labels + 1] = L.text(X + 6, Y + 1, 'E(0) = ' .. L.n(E0, 2))
end
body[#body + 1] = '<g class="arrow dashed">' .. table.concat(bounds) .. '</g>'
body[#body + 1] = table.concat(labels) .. L.text(ex + 6, oy + 15, 'E(0) = 0')
local sx, sy = to(T, E(T))
body[#body + 1] = L.text(sx + 6, sy + 4, "an energy")
body[#body + 1] = L.text(ex - 20, oy + 16, 't', 'middle') .. L.text(ox - 6, oy + 4, '0', 'end') .. L.text(ox - 6, 22, 'E', 'end')

L.write('ns-periodic-uniqueness-gronwall', 320, 172,
  'Energy against time. Dashed curves are the Gronwall bounds E(0) times e to the 2Mt with M = 1, for starting energies 0.4, 0.12 and 0.03; ' ..
  'they shrink with the start. A solid curve, an energy that obeys E prime at most 2ME, stays under the bound with the same start. ' ..
  'From E(0) = 0 the bound is the time axis itself.',
  body,
  'Grönwall’s inequality with M = 1: an energy with E′ ≤ 2ME stays under E(0)e^(2Mt). The bound shrinks with the start; for the difference of two solutions E(0) = 0, so the bound is 0.')
