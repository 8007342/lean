-- The step "The same share in the same time" of lean/explain/ns-comes-to-rest.md. Two exact flows, layers with the speed
-- e^(-(2 pi k)^2 nu t) sin(2 pi k y) for k = 1 and k = 2, both with pressure 0. What is left of the stirring is the integral of the
-- squared speed over one box, divided by its start: e^(-8 pi^2 k^2 nu t). For k = 1 this is the bound of the theorem (RestTest.lean).
-- Run from the repository root: lua tools/figures/ns-comes-to-rest-halves.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local pi, nu = math.pi, 0.01
local function v(k, y, t) return math.exp(-(2 * pi * k) ^ 2 * nu * t) * math.sin(2 * pi * k * y) end
for _, k in ipairs({ 1, 2 }) do -- layers: the equations are v_t = nu v_yy
  local y, t, h = 0.17, 0.4, 1e-4
  local vt, vyy = (v(k, y, t + h) - v(k, y, t - h)) / (2 * h), (v(k, y + h, t) - 2 * v(k, y, t) + v(k, y - h, t)) / (h * h)
  assert(math.abs(vt - nu * vyy) < 1e-5, 'not a solution')
end
local function left(k, t) return L.simpson(function(y) return v(k, y, t) ^ 2 end, 0, 1, 400) / L.simpson(function(y) return v(k, y, 0) ^ 2 end, 0, 1, 400) end
local half = math.log(2) / (8 * pi ^ 2 * nu)
for j = 1, 3 do assert(math.abs(left(1, j * half) - 2 ^ -j) < 1e-9) end
assert(math.abs(left(2, half) - 1 / 16) < 1e-9)

local to = L.frame(0, 4 * half, 0, 1, 34, 300, 18, 150)
local ox, oy = to(0, 0); local ex = to(4 * half, 0); local _, ty = to(0, 1)
local function curve(k)
  local p = {}
  for i = 0, 80 do local t = 4 * half * i / 80; p[#p + 1] = { to(t, left(k, t)) } end
  return L.path(p)
end
local body, guides = {}, {}
body[#body + 1] = '<g class="arrow"><path d="M' .. L.n(ox) .. ' ' .. L.n(oy) .. ' H' .. L.n(ex + 8) .. ' M' .. L.n(ox) .. ' ' .. L.n(oy) .. ' V10"/></g>'
for j, name in ipairs({ '½', '¼', '⅛' }) do
  local x, y = to(j * half, 2 ^ -j)
  guides[#guides + 1] = 'M' .. L.n(ox) .. ' ' .. L.n(y) .. ' H' .. L.n(x) .. ' V' .. L.n(oy)
  body[#body + 1] = L.text(28, y + 4, name, 'end') .. L.text(x, oy + 15, j == 1 and 'T' or j .. 'T', 'middle')
end
body[#body + 1] = '<g class="arrow dashed"><path d="' .. table.concat(guides, ' ') .. '"/></g>'
body[#body + 1] = '<g class="arrow"><path d="' .. curve(1) .. '"/></g><g class="arrow"><path d="' .. curve(2) .. '"/></g>'
body[#body + 1] = L.text(28, ty + 4, '1', 'end') .. L.text(ex + 8, oy + 15, 'time', 'end')
local x1, y1 = to(1.05 * half, left(1, 1.05 * half))
body[#body + 1] = L.text(x1 + 8, y1 - 19, 'one wave across the box')
body[#body + 1] = L.text(x1 + 8, y1 - 6, '= the bound of the theorem')
local x2 = to(1.22 * half, 0)
body[#body + 1] = L.text(x2, oy - 5, 'two waves')
L.write('ns-comes-to-rest-halves', 320, 172,
  'What is left of the stirring, against time, for two exact flows. With one wave across the box it is one half after the time T, a quarter after 2T, an eighth after 3T. With two waves only a sixteenth is left after T.',
  body,
  'Two exact flows of sliding layers, computed. With one wave across the box, half of F is gone after T = ln 2/(8π²ν), and the bound is met exactly. With two waves it goes faster.')
