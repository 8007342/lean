-- The small picture of "In space, a flow can only break down where its steepness has no bound" (lean/motifs/past-the-end.svg).
-- The shear flow v = (f(y, t), 0, 0) with pressure 0 and f = sum of a_k sin(2 pi k y) exp(-4 pi^2 k^2 nu t) is an exact solution. Its total
-- steepness is the integral of f_y^2 over the box, sum of (2 pi k a_k)^2 / 2 * exp(-8 pi^2 k^2 nu t). For such a flow it only falls.
-- The plain curve ends at T, the coloured one starts at t0 < T and goes on past T.
-- Run from the repository root: lua tools/figures/ns-space-continuation-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local nu, waves = 1, { [1] = 1, [2] = 0.45, [4] = 0.2 }
local function X(t)
  local s = 0
  for k, a in pairs(waves) do s = s + (2 * math.pi * k * a) ^ 2 / 2 * math.exp(-8 * math.pi ^ 2 * k ^ 2 * nu * t) end
  return s
end
for _, t in ipairs({ 0, 0.004 }) do -- the formula agrees with the integral of f_y^2
  local function fy(y)
    local s = 0
    for k, a in pairs(waves) do s = s + 2 * math.pi * k * a * math.cos(2 * math.pi * k * y) * math.exp(-4 * math.pi ^ 2 * k ^ 2 * nu * t) end
    return s * s
  end
  assert(math.abs(L.simpson(fy, 0, 1) - X(t)) < 1e-6)
end
local T, t0, T1 = 0.0075, 0.0055, 0.0125
local at = L.frame(0, 0.013, 0, 1.3 * X(0), 14, 150, 10, 90)
local function curve(a, b)
  local p = {}
  for j = 0, 60 do local t = a + (b - a) * j / 60; p[#p + 1] = { at(t, X(t)) } end
  return L.path(p)
end
local X0, Y0 = at(0, 0); local XE, top = at(0.013, 1.3 * X(0)); local _, YE = at(0, 1.12 * X(0)); local XT, YT = at(T, X(T))
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">',
  ('<path class="si" d="%s"/>'):format(L.path({ { X0, top }, { X0, Y0 }, { XE, Y0 } })),
  ('<path class="si" d="%s" stroke-dasharray="3 4"/>'):format(L.path({ { X0, YE }, { XE, YE } })),
  ('<path class="si" d="%s"/>'):format(curve(0, T)),
  ('<path class="sa" d="%s"/>'):format(curve(t0, T1)),
  ('<circle class="si" cx="%s" cy="%s" r="4"/>'):format(L.n(XT), L.n(YT)), '</svg>' }
local w = assert(io.open('lean/motifs/past-the-end.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
