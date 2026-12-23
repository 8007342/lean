-- zeta-zeros-near-height-discs: the two discs round 2 + iT of radii 15/8 and 7/4, drawn to scale for T = 50, with
-- the box of zeros that the theorem counts and the zeros of zeta nearby, found as sign changes of Hardy's Z.
-- Run from the repository root: lua tools/figures/zeta-zeros-near-height-discs.lua
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local T, R, r = 50, 15 / 8, 7 / 4
local x0, x1, y0, y1 = 0, 4.2, T - 2.15, T + 2.15
local L, Rm, Tm, Bm = 44, 8, 8, 26
local scale = (320 - L - Rm) / (x1 - x0)
local P = N.frame { W = 320, H = math.floor((y1 - y0) * scale + Tm + Bm + 0.5), L = L, R = Rm, T = Tm, Bm = Bm, x0 = x0, x1 = x1, y0 = y0, y1 = y1 }
local function circle(cx, cy, rad, cls)
  P:add(string.format('<circle class="%s" cx="%s" cy="%s" r="%s"/>', cls, N.f(P.X(cx)), N.f(P.Y(cy)), N.f(rad * scale)))
end
circle(2, T, R, 's1')
circle(2, T, r, 's2')
P:add(string.format('<rect class="s3" x="%s" y="%s" width="%s" height="%s"/>', N.f(P.X(0.5)), N.f(P.Y(T + 0.5)), N.f(0.5 * scale), N.f(scale)))
P:axes({ { 1 / 8, '' }, { 0.5, '½' }, { 1, '1' }, { 2, '2' }, { 4, '4' } }, { { T - 2, '48' }, { T - 0.5, '49.5' }, { T + 0.5, '50.5' }, { T + 2, '52' } })
P:vline(0.5)
P:curve({ { 1, y0 }, { 1, y1 } })
P:curve({ { 0.5, T - 0.5 }, { 1, T - 0.5 }, { 1, T + 0.5 }, { 0.5, T + 0.5 }, { 0.5, T - 0.5 } })
local zs = N.zeros(y0, y1)
local dots = { string.format('<circle cx="%s" cy="%s" r="3"/>', N.f(P.X(2)), N.f(P.Y(T))) }
local names = {}
for _, g in ipairs(zs) do
  dots[#dots + 1] = string.format('<circle cx="%s" cy="%s" r="4"/>', N.f(P.X(0.5)), N.f(P.Y(g)))
  names[#names + 1] = string.format('%.2f', g)
end
P:add('<g class="dot">' .. table.concat(dots) .. '</g>')
P:text(2, T + 0.2, '2 + 50i', 'middle')
P:text(3.2, T + 1.75, 'R = 15/8', 'start')
P:text(2, T - 1.2, 'r = 7/4', 'middle')
P:text(P.X(1 / 8), P.H - Bm + 17, '⅛', 'middle', true)
for _, g in ipairs(zs) do P:text(1.08, g - 0.07, string.format('zero at %.2f', g), 'start') end
N.write('zeta-zeros-near-height-discs', P:svg(string.format('To scale, for T equal to 50: a large disc of radius 15 over 8 and a smaller one of radius 7 over 4, both centred at 2 plus 50 i. The large disc reaches left to real part 1 over 8. A small box from real part one half to 1 and height 49.5 to 50.5 lies inside the smaller disc. Dots on the line of real part one half mark the zeros of zeta near there, at heights %s.', table.concat(names, ' and '))),
  string.format('The discs round 2 + 50i, drawn to scale, and the box of zeros the theorem counts. The dots are the zeros of zeta nearby, at heights %s, computed from Hardy’s Z function.', table.concat(names, ' and ')))
