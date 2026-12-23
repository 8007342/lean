-- The step "The enstrophy goes down" of lean/explain/ns-enstrophy-plane.md, on an exact solution in the whole plane:
-- the Lamb-Oseen vortex, omega(r, t) = G/(4 pi nu t) e^(-r^2/(4 nu t)), with G = 1 and nu = 1/4. It solves
-- d omega/dt = nu Laplacian omega (the flow carries it around in circles, which changes nothing), and its enstrophy
-- 2 pi Int omega^2 r dr is computed numerically at t = 1, 2, 4.
-- Run from the repository root: lua tools/figures/ns-enstrophy-plane-decay.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local G, nu = 1, 0.25
local function w(r, t) return G / (4 * math.pi * nu * t) * math.exp(-r * r / (4 * nu * t)) end
-- check the heat equation in the plane for a radial function: w_t = nu (w_rr + w_r / r)
for _, p in ipairs({ { 0.4, 1.3 }, { 1.1, 2.2 } }) do
  local r, t, h = p[1], p[2], 1e-4
  local wt = (w(r, t + h) - w(r, t - h)) / (2 * h)
  local wrr = (w(r + h, t) - 2 * w(r, t) + w(r - h, t)) / (h * h)
  local wr = (w(r + h, t) - w(r - h, t)) / (2 * h)
  assert(math.abs(wt - nu * (wrr + wr / r)) < 1e-5, 'not a solution')
end

local to = L.frame(-3, 3, 0, 0.34, 30, 230, 20, 150)
local body = {}
local ox, oy = to(-3, 0)
local ex = to(3, 0)
local cx = to(0, 0)
body[#body + 1] = '<g class="arrow"><path d="M' .. L.n(ox) .. ' ' .. L.n(oy) .. ' H' .. L.n(ex) .. ' M' .. L.n(cx) .. ' ' .. L.n(oy) .. ' V16"/></g>'
local said = {}
for k, t in ipairs({ 1, 2, 4 }) do
  local pts = {}
  for i = 0, 200 do local r = -3 + 6 * i / 200; pts[#pts + 1] = { to(r, w(math.abs(r), t)) } end
  local Z = L.simpson(function(r) return w(r, t) ^ 2 * 2 * math.pi * r end, 0, 12, 20000)
  assert(math.abs(Z - G * G / (8 * math.pi * nu * t)) < 1e-9)
  said[k] = Z
  body[#body + 1] = '<g class="arrow' .. (k == 2 and ' dashed' or '') .. '"><path d="' .. L.path(pts) .. '"/></g>'
  local _, Y = to(0, w(0, t))
  body[#body + 1] = L.text(244, Y + 4, 't = ' .. t .. ': ' .. string.format('%.3f', Z))
end
body[#body + 1] = L.text(244, 14, 'enstrophy') .. L.text(cx + 6, 26, 'ω') .. L.text(ex, oy + 15, 'across the vortex', 'end')

L.write('ns-enstrophy-plane-decay', 320, 172,
  'The vorticity across a vortex in the plane at times 1, 2 and 4: a bell that gets lower and wider. ' ..
  'Its enstrophy, the integral of the vorticity squared, falls from ' .. L.n(said[1], 3) .. ' to ' .. L.n(said[2], 3) .. ' to ' .. L.n(said[3], 3) .. '.',
  body,
  'An exact solution in the whole plane, the Lamb–Oseen vortex with viscosity ν = ¼: friction spreads the vorticity out, and its enstrophy halves each time t doubles.')
