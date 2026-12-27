-- The small picture of "In space, a smooth flow without friction stays smooth for a short time" (lean/motifs/big-start-short-time.svg).
-- galerkin3_Hm_local in Euler2D/Local.lean takes the time T = 1/(2 C (1 + A)), where A bounds the squared H^3 norm of the start.
-- Across: A. Up: T. The curve never reaches 0. The dots are A = 1, 2, 4, 8.
-- Run from the repository root: lua tools/figures/ns-space-frictionless-short-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local C = 1
local function T(A) return 1 / (2 * C * (1 + A)) end
-- with y' = C (1 + y)^2 and y(0) = A, y is exactly 1 + 2A at that time: the bound 2 (1 + A) of the proof holds
for _, A in ipairs({ 1, 4 }) do
  local y, n = A, 2000
  for _ = 1, n do y = L.rk4(function(_, z) return C * (1 + z) ^ 2 end, 0, y, T(A) / n) end
  assert(math.abs(y - (1 + 2 * A)) < 1e-6)
end
local at = L.frame(0, 10, 0, 0.55, 14, 150, 10, 90)
local p = {}
for j = 0, 80 do local A = 10 * (j / 80) ^ 2; p[#p + 1] = { at(A, T(A)) } end
local X0, Y0 = at(0, 0); local X1 = at(10, 0); local _, top = at(0, 0.55)
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">',
  ('<path class="si" d="%s"/>'):format(L.path({ { X0, top }, { X0, Y0 }, { X1, Y0 } })) }
for _, A in ipairs({ 1, 2, 4, 8 }) do
  local x, y = at(A, T(A))
  out[#out + 1] = ('<path class="si" d="%s" stroke-dasharray="3 4"/>'):format(L.path({ { x, y }, { x, Y0 } }))
end
out[#out + 1] = ('<path class="sa" d="%s"/>'):format(L.path(p))
for _, A in ipairs({ 1, 2, 4, 8 }) do
  local x, y = at(A, T(A)); out[#out + 1] = ('<circle class="ft" cx="%s" cy="%s" r="3"/>'):format(L.n(x), L.n(y))
end
out[#out + 1] = '</svg>'
local f = assert(io.open('lean/motifs/big-start-short-time.svg', 'w')); f:write(table.concat(out, '\n'), '\n'); f:close()
