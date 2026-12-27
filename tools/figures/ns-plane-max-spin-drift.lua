-- The step "Everywhere, and not at one place" of lean/explain/ns-plane-max-spin.md: layers with friction, carried across by a wind of
-- speed 1. v = (e^(-4 pi^2 nu t) sin(2 pi (y - t)), 1), so omega = d1 v2 - d2 v1 = -2 pi e^(-4 pi^2 nu t) cos(2 pi (y - t)), with nu = 1/100.
-- For nu = 0 this is `drift` of LeanBoard/PlaneSpin/Attack.lean. Run from the repository root: lua tools/figures/ns-plane-max-spin-drift.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local pi, nu = math.pi, 0.01
local function w(y, t) return -2 * pi * math.exp(-4 * pi ^ 2 * nu * t) * math.cos(2 * pi * (y - t)) end
-- the equation of the spin: w_t + v2 w_y = nu w_yy, with v2 = 1 (nothing depends on x)
for _, p in ipairs({ { 0.13, 0.2 }, { 0.6, 0.45 }, { 0.9, 0.05 } }) do
  local y, t, h = p[1], p[2], 1e-4
  local wt, wy = (w(y, t + h) - w(y, t - h)) / (2 * h), (w(y + h, t) - w(y - h, t)) / (2 * h)
  local wyy = (w(y + h, t) - 2 * w(y, t) + w(y - h, t)) / (h * h)
  assert(math.abs(wt + wy - nu * wyy) < 1e-4, 'not a solution')
end
local top = {}
for k, t in ipairs({ 0, 0.25, 0.5 }) do
  local m = 0
  for i = 0, 2000 do m = math.max(m, math.abs(w(i / 2000, t))) end
  top[k] = m
end
assert(top[1] > top[2] and top[2] > top[3])          -- the greatest size falls
assert(w(0, 0) < w(0, 0.25) and w(0, 0.25) < w(0, 0.5) and w(0, 0.5) > 5) -- the spin at the place 0 rises

local to = L.frame(0, 1, -2 * pi, 2 * pi, 40, 226, 24, 144)
local ox, zero = to(0, 0); local ex, up = to(1, 2 * pi); local down = select(2, to(0, -2 * pi))
local body = {
  '<g class="arrow"><path d="M' .. L.n(ox) .. ' ' .. L.n(down + 6) .. ' V12 M' .. L.n(ox) .. ' ' .. L.n(zero) .. ' H' .. L.n(ex + 8) .. '"/></g>',
  '<g class="arrow dashed"><path d="M' .. L.n(ox) .. ' ' .. L.n(up) .. ' H' .. L.n(ex) .. ' M' .. L.n(ox) .. ' ' .. L.n(down) .. ' H' .. L.n(ex) .. '"/></g>',
}
for _, t in ipairs({ 0, 0.5 }) do
  local p = {}
  for i = 0, 100 do p[#p + 1] = { to(i / 100, w(i / 100, t)) } end
  body[#body + 1] = '<g class="arrow"><path d="' .. L.path(p) .. '"/></g>'
end
for _, t in ipairs({ 0, 0.5 }) do
  local x, y = to(0, w(0, t))
  body[#body + 1] = '<g class="dot"><circle cx="' .. L.n(x) .. '" cy="' .. L.n(y) .. '" r="4"/></g>'
end
body[#body + 1] = L.text(ox - 8, up + 4, '2π', 'end') .. L.text(ox - 8, down + 4, '−2π', 'end') .. L.text(ox - 8, zero + 4, '0', 'end')
local _, a = to(1, w(1, 0)); local _, b = to(1, w(1, 0.5))
body[#body + 1] = L.text(ex + 10, a + 4, 't = 0') .. L.text(ex + 10, b + 4, 't = ½') .. L.text((ox + ex) / 2, down + 20, 'across the layers', 'middle')
L.write('ns-plane-max-spin-drift', 300, 172,
  'The spin across the layers at two times. At the time 0 it is a wave between −2π and 2π, and lowest at the left edge. At the time ½ the wave has moved by half its length and is lower: it stays between ' ..
  L.n(-top[3], 1) .. ' and ' .. L.n(top[3], 1) .. '. At the left edge the spin has gone from the lowest value to the highest.',
  body,
  'An exact flow, computed from its formula: layers with viscosity 1/100, carried across by a wind of speed 1. All values stay between the dashed lines, and the greatest falls from ' ..
  L.n(top[1], 2) .. ' to ' .. L.n(top[3], 2) .. '. But at the place of the dots the spin goes from the lowest value to the highest.')
