-- The small picture of "In space, a slow flow stays smooth for ever" (lean/motifs/friction-wins.svg).
-- SlowModes.lean: with G the squared gradient on the waves and L = sum of |k|^4 |u(k)|^2, G' <= (-2 a + 4 pi sqrt(52 G)) L,
-- a = 4 pi^2 nu. The curve is the factor in front of L against G. It is 0 at G = 4 pi^2 nu^2 / 52, the dot. The theorem asks for a
-- quarter of that, so that a part of the friction is left over.
-- Run from the repository root: lua tools/figures/ns-space-slow-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local nu = 1
local a = 4 * math.pi ^ 2 * nu
local function f(G) return -2 * a + 4 * math.pi * math.sqrt(52 * G) end
local G0 = 4 * math.pi ^ 2 * nu ^ 2 / 52
assert(math.abs(f(G0)) < 1e-9 and math.abs(f(G0 / 4) + a) < 1e-9) -- at the bound of the theorem half of the friction is left
local at = L.frame(0, 1.9 * G0, -2 * a, 0.9 * a, 14, 150, 10, 90)
local function curve(from, to)
  local p = {}
  for j = 0, 60 do local s = math.sqrt(from) + (math.sqrt(to) - math.sqrt(from)) * j / 60; p[#p + 1] = { at(s * s, f(s * s)) } end
  return L.path(p)
end
local X0, Y0 = at(0, 0); local XE = at(1.9 * G0, 0); local XD, YD = at(G0, 0); local _, top = at(0, 0.9 * a); local _, low = at(0, -2 * a)
local XA = at(0.35 * G0, 0)
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">',
  ('<path class="si" d="%s"/>'):format(L.path({ { X0, top }, { X0, low } })),
  ('<path class="si" d="%s"/>'):format(L.path({ { X0, Y0 }, { XE, Y0 } })),
  ('<path class="si" d="%s"/>'):format(L.head(XA, Y0, -1, 0, 7)),
  ('<path class="si" d="%s" stroke-dasharray="3 4"/>'):format(curve(G0, 1.9 * G0)),
  ('<path class="sa" d="%s"/>'):format(curve(0, G0)),
  ('<circle class="ft" cx="%s" cy="%s" r="3.5"/>'):format(L.n(XD), L.n(YD)), '</svg>' }
local w = assert(io.open('lean/motifs/friction-wins.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
