-- polya-vinogradov-waves: the partial sums of the geometric sum of e(an/q), for q = 11 and a = 3, in the complex
-- plane. They walk round a circle of diameter 1/sin(pi a/q) = 2/|e(a/q) - 1|, so no partial sum is longer than that.
-- Run from the repository root: lua tools/figures/polya-vinogradov-waves.lua
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local C = N.C
local q, a = 11, 3
local w = C.expi(2 * math.pi * a / q)
local centre = C.div({ -1, 0 }, C.sub(w, { 1, 0 }))
local rho = 1 / C.abs(C.sub(w, { 1, 0 }))
-- an equal scale on both axes
local half = rho * 1.18
local P = N.frame { W = 320, H = 220, L = 10, R = 110, T = 10, Bm = 10,
  x0 = centre[1] - half, x1 = centre[1] + half, y0 = centre[2] - half, y1 = centre[2] + half }
local circ = {}
for k = 0, 96 do
  local z = C.add(centre, C.scale(C.expi(2 * math.pi * k / 96), rho))
  circ[#circ + 1] = { z[1], z[2] }
end
P:curve(circ, 'arrow dashed')
local walk, z, dots = { { 0, 0 } }, { 0, 0 }, {}
local far = 0
for n = 0, q - 1 do
  z = C.add(z, C.expi(2 * math.pi * a * n / q))
  walk[#walk + 1] = { z[1], z[2] }
  far = math.max(far, C.abs(z))
end
P:curve(walk)
for _, p in ipairs(walk) do dots[#dots + 1] = string.format('<circle cx="%s" cy="%s" r="3.5"/>', N.f(P.X(p[1])), N.f(P.Y(p[2]))) end
P:add('<g class="dot">' .. table.concat(dots) .. '</g>')
P:text(P.X(0) - 6, P.Y(0) + 16, '0', 'middle', true)
local tx = P.W - P.R + 8
P:text(tx, 60, 'q = 11, a = 3', 'start', true)
P:text(tx, 90, 'each step: 1', 'start', true)
P:text(tx, 120, string.format('diameter %.2f', 2 * rho), 'start', true)
P:text(tx, 150, string.format('longest sum %.2f', far), 'start', true)
N.write('polya-vinogradov-waves', P:svg(string.format('The sums of e of 3n over 11, for n from 0 up to N, drawn as a walk of unit steps in the plane starting at 0. Every point of the walk lies on one dashed circle of diameter %.2f, and after 11 steps the walk is back at 0.', 2 * rho)),
  string.format('The inner sum for q = 11 and a = 3, one unit step at a time. All its partial sums lie on a circle of diameter 2/|e(a/q) − 1| ≈ %.2f, however long the sum runs.', 2 * rho))
