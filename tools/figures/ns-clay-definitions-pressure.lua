-- The step "Why the pressure must repeat" of lean/explain/ns-clay-definitions.md, along the first direction.
-- v(x, t) = t c is the same everywhere, so (v . grad) v = 0 and Laplacian v = 0; the equation asks d_t v = c = -grad p.
-- p(x) = -c . x does it, with no force. Over each box of length 1 it changes by -c_1, so it does not repeat.
-- Here c = (0.8, 0, 0); the dashed curve is a pressure that does repeat, for comparison.
-- Run from the repository root: lua tools/figures/ns-clay-definitions-pressure.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local c1 = 0.8
local function p(x) return -c1 * x end
local function v(_, t) return t * c1 end
-- d_t v + grad p = 0 at a few points (finite differences)
for _, q in ipairs({ { 0.3, 0.5 }, { 1.7, 2.0 }, { 2.4, 0.1 } }) do
  local x, t, h = q[1], q[2], 1e-6
  local dt = (v(x, t + h) - v(x, t - h)) / (2 * h)
  local dp = (p(x + h) - p(x - h)) / (2 * h)
  assert(math.abs(dt + dp) < 1e-8)
end
local function rep(x) return 0.35 * math.sin(2 * math.pi * x) + 0.15 * math.cos(4 * math.pi * x) - 1.9 end

local to = L.frame(0, 3, -2.6, 0.9, 30, 300, 40, 160)
local body = {}
-- the three boxes
for k = 0, 2 do
  local X0, Y0 = to(k, 0.9)
  local X1, Y1 = to(k + 1, -2.6)
  body[#body + 1] = string.format('<rect class="%s" x="%s" y="%s" width="%s" height="%s"/>', k % 2 == 0 and 's3' or 's2', L.n(X0), L.n(Y0), L.n(X1 - X0), L.n(Y1 - Y0))
end
local pts, rpts = {}, {}
for i = 0, 300 do local x = 3 * i / 300; pts[#pts + 1] = { to(x, p(x)) }; rpts[#rpts + 1] = { to(x, rep(x)) } end
local ox, oy = to(0, 0)
local ex = to(3, 0)
local marks = {}
local labels = {}
for k = 0, 3 do
  local X, Y = to(k, p(k))
  marks[#marks + 1] = string.format('<circle cx="%s" cy="%s" r="3.5"/>', L.n(X), L.n(Y))
  if k < 3 then
    local Xm, Ym = to(k + 0.5, 0.4)
    labels[#labels + 1] = L.text(Xm, Ym, 'p drops ' .. L.n(p(k) - p(k + 1), 1), 'middle')
  end
end
body[#body + 1] = '<g class="arrow"><path d="M' .. L.n(ox) .. ' ' .. L.n(oy) .. ' H' .. L.n(ex) .. '"/><path d="' .. L.path(pts) .. '"/></g>'
body[#body + 1] = '<g class="arrow dashed"><path d="' .. L.path(rpts) .. '"/></g>'
body[#body + 1] = '<g class="dot">' .. table.concat(marks) .. '</g>' .. table.concat(labels)
-- the velocity t c, the same arrow everywhere (drawn at t = 1)
local arrows = {}
for k = 0, 5 do
  local X = 30 + 45 * k + 10
  arrows[#arrows + 1] = L.path({ { X, 22 }, { X + 26, 22 } }) .. ' ' .. L.head(X + 26, 22, 1, 0, 6)
end
body[#body + 1] = '<g class="arrow"><path d="' .. table.concat(arrows, ' ') .. '"/></g>'
body[#body + 1] = L.text(24, oy + 4, '0', 'end') .. L.text(24, 26, 'v', 'end') .. L.text(300, 178, 'x₁ across three boxes', 'end')
local lx, ly = to(1.25, -0.6)
body[#body + 1] = L.text(lx, ly, 'p = −c·x')

L.write('ns-clay-definitions-pressure', 320, 186,
  'Three boxes side by side along the first direction. Above them, equal arrows: the fluid moves the same everywhere and speeds up. ' ..
  'Below, the pressure p = minus c dot x is a straight falling line that drops by 0.8 over each box, so it does not repeat. ' ..
  'A dashed wavy curve, a pressure that does repeat, comes back to the same value at the end of every box.',
  body,
  'With c₁ = 0.8, the pressure p = −c·x that pushes the whole fluid drops by 0.8 over every box. A repeating pressure (dashed) must come back to its value, so it cannot push like this.')
