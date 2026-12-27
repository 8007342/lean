-- The small picture of "An approximate flow as a certificate" (lean/motifs/flow-in-a-tube.svg): the dashed line is the approximate flow, the two thin
-- lines are the barrier around it, and the exact flow stays between them. The barrier solves b' = 1.1 b + 0.5 with b(0) = 0.25, the exact
-- line is drawn by hand inside it: a sketch, not the solution of an equation. That it stays inside is asserted below.
-- Run from the repository root: lua tools/figures/ns-space-certificate-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local a, r, b0 = 1.1, 0.5, 0.25
local function w(t) return 1.6 * math.exp(-1.4 * t) * math.cos(4 * t) end
local function b(t) return (b0 + r / a) * math.exp(a * t) - r / a end
local function e(t) return 0.45 * b(t) * math.sin(2.2 * t + 0.4) end
for i = 1, 200 do local t = 1.5 * i / 200; assert(math.abs(e(t)) < b(t)) end
local at = L.frame(0, 1.5, -3.2, 3.4, 12, 148, 10, 92)
local function line(f) local p = {}; for i = 0, 60 do local t = 1.5 * i / 60; p[#p + 1] = { at(t, f(t)) } end; return L.path(p) end
local ex, ey = at(1.5, w(1.5) + e(1.5))
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">',
  ('<path class="si" d="%s"/>'):format(line(function(t) return w(t) + b(t) end)),
  ('<path class="si" d="%s"/>'):format(line(function(t) return w(t) - b(t) end)),
  ('<path class="si" d="%s" stroke-dasharray="3 4"/>'):format(line(w)),
  ('<path class="sa" d="%s"/>'):format(line(function(t) return w(t) + e(t) end)),
  ('<circle class="ft" cx="%s" cy="%s" r="4"/>'):format(L.n(ex), L.n(ey)), '</svg>' }
local f = assert(io.open('lean/motifs/flow-in-a-tube.svg', 'w'))
f:write(table.concat(out, '\n'), '\n'); f:close()
