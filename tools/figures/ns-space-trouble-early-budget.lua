-- The step "A slow moment" of lean/explain/ns-space-trouble-early.md, for nu = 1 and the sliding layers of RestTest.lean in space with
-- the energy E = 0.1 at the start: the energy is E e^(-8 pi^2 t), and it falls at the rate 2 nu S, S the total steepness. The straight line
-- E - 2 nu^3 t is what would be left if S were always nu^2. It is 0 at E/(2 nu^3). The slow moment is where the curve is as steep as the line.
-- Run from the repository root: lua tools/figures/ns-space-trouble-early-budget.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local pi, nu, E = math.pi, 1, 0.1
local A = math.sqrt(2 * E) -- the layers A e^(-4 pi^2 nu t) sin(2 pi y)
local function energy(t) return L.simpson(function(y) return (A * math.exp(-4 * pi ^ 2 * nu * t) * math.sin(2 * pi * y)) ^ 2 end, 0, 1, 400) end
local function steep(t) return L.simpson(function(y) return (A * math.exp(-4 * pi ^ 2 * nu * t) * 2 * pi * math.cos(2 * pi * y)) ^ 2 end, 0, 1, 400) end
assert(math.abs(energy(0) - E) < 1e-9)
for _, t in ipairs({ 0.003, 0.02 }) do assert(math.abs((energy(t + 1e-5) - energy(t - 1e-5)) / 2e-5 + 2 * nu * steep(t)) < 1e-5) end
local stop = E / (2 * nu ^ 3)
local slow = math.log(4 * pi ^ 2 * E / nu ^ 2) / (8 * pi ^ 2 * nu)
assert(math.abs(steep(slow) - nu ^ 2) < 1e-9 and slow < stop and steep(0) > nu ^ 2)

local to = L.frame(0, 1.5 * stop, 0, E, 30, 300, 22, 140)
local ox, oy = to(0, 0); local ex = to(1.5 * stop, 0); local sx = to(stop, 0); local _, ty = to(0, E)
local p = {}
for i = 0, 90 do local t = 1.5 * stop * i / 90; p[#p + 1] = { to(t, energy(t)) } end
local mx, my = to(slow, energy(slow))
local body = {
  '<g class="arrow"><path d="M' .. L.n(ox) .. ' ' .. L.n(oy) .. ' H' .. L.n(ex + 8) .. ' M' .. L.n(ox) .. ' ' .. L.n(oy) .. ' V12"/></g>',
  '<g class="arrow dashed"><path d="' .. L.path({ { ox, ty }, { sx, oy } }) .. ' M' .. L.n(mx) .. ' ' .. L.n(my) .. ' V' .. L.n(oy) .. '"/></g>',
  '<g class="arrow"><path d="' .. L.path(p) .. '"/></g>',
  '<g class="arrow"><path d="M' .. L.n(sx) .. ' ' .. L.n(oy + 4) .. ' V' .. L.n(ty) .. '"/></g>',
  '<g class="dot"><circle cx="' .. L.n(mx) .. '" cy="' .. L.n(my) .. '" r="4"/></g>',
  L.text(24, ty + 4, 'E', 'end'),
  L.text(mx, oy + 15, 'slow moment', 'middle'),
  L.text(sx, oy + 15, 'E/(2ν³)', 'middle'),
  L.text(ex + 8, oy + 15, 'time', 'end'),
  L.text(sx + 8, ty + 14, 'no breakdown'), L.text(sx + 8, ty + 28, 'from here on'),
}
local lx, ly = to(0.27 * stop, 0.73 * E)
body[#body + 1] = L.text(lx + 6, ly - 4, 'steepness always ν²')
L.write('ns-space-trouble-early-budget', 320, 164,
  'Energy against time. A straight dashed line falls from E to zero at the time E over 2 nu cubed: what is left if the steepness is always nu squared. The curve of an exact flow falls faster at first and then slower. A dot marks the moment when both are equally steep. After the time E over 2 nu cubed there can be no breakdown.',
  body,
  'The energy of an exact flow of sliding layers, computed for ν = 1 and E = 0.1. If the steepness stayed above ν², the energy would stay below the dashed line and run out. At the dot the steepness is exactly ν².')
