-- The small picture of "In the plane, a smooth flow without friction can go on smoothly for ever" (lean/motifs/steep-but-finite.svg).
-- Apriori.lean bounds the change of the vorticity by the solution of y' = y (1 + log y), y(0) = 1 (constants set to 1): that is
-- y = exp(e^t - 1), finite at every time. The dashed curve is y' = y^2, y(0) = 1, which is 1/(1 - t) and becomes infinite at t = 1.
-- Run from the repository root: lua tools/figures/ns-plane-frictionless-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local function y(t) return math.exp(math.exp(t) - 1) end
local function q(t) return 1 / (1 - t) end
local u, w, n = 1, 1, 2000 -- the two formulas agree with numerical solutions
for i = 0, n - 1 do
  u = L.rk4(function(_, z) return z * (1 + math.log(z)) end, i / n, u, 1 / n)
  w = L.rk4(function(_, z) return z * z end, 0.5 * i / n, w, 0.5 / n)
end
assert(math.abs(u - y(1)) < 1e-8 and math.abs(w - q(0.5)) < 1e-8)
local TOP, END = 9.5, math.log(1 + math.log(9.5)) -- the full curve leaves the picture at the top, at this time
assert(math.abs(y(END) - TOP) < 1e-9)
local at = L.frame(0, 1.35, 0, TOP, 14, 150, 8, 90)
local function curve(f, to) local p = {}; for j = 0, 60 do p[#p + 1] = { at(to * j / 60, f(to * j / 60)) } end; return L.path(p) end
local X0, Y0 = at(0, 0); local X1 = at(1.35, 0); local XB = at(1, 0); local _, top = at(0, TOP); local XS, YS = at(0, 1)
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">',
  ('<path class="si" d="%s"/>'):format(L.path({ { X0, top }, { X0, Y0 }, { X1, Y0 } })),
  ('<path class="si" d="%s" stroke-dasharray="1 4"/>'):format(L.path({ { XB, top }, { XB, Y0 } })),
  ('<path class="si" d="%s" stroke-dasharray="3 4"/>'):format(curve(q, 1 - 1 / TOP)),
  ('<path class="sa" d="%s"/>'):format(curve(y, END)),
  ('<circle class="ft" cx="%s" cy="%s" r="3.5"/>'):format(L.n(XS), L.n(YS)), '</svg>' }
local f = assert(io.open('lean/motifs/steep-but-finite.svg', 'w')); f:write(table.concat(out, '\n'), '\n'); f:close()
