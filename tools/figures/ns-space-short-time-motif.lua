-- The small picture of "In space, a smooth flow stays smooth for a short time" (lean/motifs/sure-for-a-while.svg).
-- The proof bounds the flow by the solution of z' = K z^2, z(0) = z0 (z = 1 + Y, see galerkin3_local_H2_bound), and stops at
-- T = 1/(2 K z0), where z = 2 z0. The curve is that solution, drawn up to T only.
-- Run from the repository root: lua tools/figures/ns-space-short-time-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local K, z0 = 1, 1
local T = 1 / (2 * K * z0)
local function z(t) return z0 / (1 - K * z0 * t) end
local y, n = z0, 1000 -- the formula agrees with a numerical solution
for i = 0, n - 1 do y = L.rk4(function(_, u) return K * u * u end, i * T / n, y, T / n) end
assert(math.abs(y - z(T)) < 1e-9 and math.abs(z(T) - 2 * z0) < 1e-12)
local at = L.frame(0, 1.25 * T, 0, 2.4, 14, 150, 10, 90)
local function line(x1, y1, x2, y2) return L.path({ { x1, y1 }, { x2, y2 } }) end
local pts = {}
for j = 0, 60 do pts[#pts + 1] = { at(T * j / 60, z(T * j / 60)) } end
local X0, Y0 = at(0, 0); local X1 = at(1.25 * T, 0); local XT, YT = at(T, z(T)); local _, top = at(0, 2.4)
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">',
  ('<path class="si" d="%s"/>'):format(L.path({ { X0, top }, { X0, Y0 }, { X1, Y0 } })),
  ('<path class="si" d="%s" stroke-dasharray="3 4"/>'):format(line(XT, top, XT, Y0)),
  ('<path class="sa" d="%s"/>'):format(L.path(pts)),
  ('<circle class="ft" cx="%s" cy="%s" r="3.5"/>'):format(L.n(XT), L.n(YT)), '</svg>' }
local w = assert(io.open('lean/motifs/sure-for-a-while.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
