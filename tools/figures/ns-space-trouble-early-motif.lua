-- The small picture of "In a flow with friction, trouble can only come early" (lean/motifs/trouble-only-early.svg): the energy that would be left
-- if the total steepness were always nu^2, the line E - 2 nu^3 t. It is used up at E/(2 nu^3), the dot. After it the time line is solid.
-- Run from the repository root: lua tools/figures/ns-space-trouble-early-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local nu, E = 1, 0.1
local stop = E / (2 * nu ^ 3)
local at = L.frame(0, 2.2 * stop, 0, E, 14, 146, 16, 78)
local x0, y0 = at(0, 0); local xs = at(stop, 0); local x1 = at(2.2 * stop, 0); local _, top = at(0, E)
assert(math.abs(E - 2 * nu ^ 3 * stop) < 1e-12)
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">',
  ('<path class="si" d="%s"/>'):format(L.path({ { x0, top }, { x0, y0 } })),
  ('<path class="si" d="%s" stroke-dasharray="3 4"/>'):format(L.path({ { x0, y0 }, { xs, y0 } })),
  ('<path class="si" d="%s"/>'):format(L.path({ { x0, top }, { xs, y0 } })),
  ('<path class="sa" d="%s"/>'):format(L.path({ { xs, y0 }, { x1, y0 } })),
  ('<path class="sa" d="%s"/>'):format(L.head(x1, y0, 1, 0, 8)),
  ('<circle class="ft" cx="%s" cy="%s" r="4"/>'):format(L.n(xs), L.n(y0)), '</svg>' }
local w = assert(io.open('lean/motifs/trouble-only-early.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
