-- The small picture of "In the plane, a smooth flow can go on smoothly for ever" (lean/motifs/calming-waves.svg), from an exact solution.
-- The shear flow v(x, y, t) = (f(y, t), 0) with pressure 0 solves the Navier-Stokes equations when f_t = nu f_yy: it has no
-- divergence, and (v . grad) v = 0. Here f is a sum of three waves, a_k sin(2 pi k y) exp(-4 pi^2 k^2 nu t), drawn over one period.
-- Run from the repository root: lua tools/figures/ns-plane-global-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local nu, waves = 1, { [1] = 1, [3] = 0.7, [7] = 0.5 }
local function f(y, t)
  local s = 0
  for k, a in pairs(waves) do s = s + a * math.sin(2 * math.pi * k * y) * math.exp(-4 * math.pi ^ 2 * k ^ 2 * nu * t) end
  return s
end
for _, p in ipairs({ { 0.13, 0.0004 }, { 0.61, 0.002 } }) do -- the equation holds
  local y, t, h = p[1], p[2], 1e-5
  local ft = (f(y, t + h) - f(y, t - h)) / (2 * h)
  local fyy = (f(y + h, t) - 2 * f(y, t) + f(y - h, t)) / (h * h)
  assert(math.abs(ft - nu * fyy) < 2e-2 * math.max(1, math.abs(ft)), 'not a solution')
end
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }
for i, t in ipairs({ 0, 0.0007, 0.006 }) do
  local cx, pts = 28 + 52 * (i - 1), {}
  for j = 0, 120 do pts[#pts + 1] = { cx + 13 * f(j / 120, t), 92 - 84 * j / 120 } end
  out[#out + 1] = ('<path class="si" d="M%s 8 V92" stroke-dasharray="3 4"/>'):format(L.n(cx))
  out[#out + 1] = ('<path class="sa" d="%s"/>'):format(L.path(pts))
end
out[#out + 1] = '</svg>'
local w = assert(io.open('lean/motifs/calming-waves.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
