-- The step "Turn it upside down" of lean/explain/ns-square-blowup.md: solve u' = u^2 numerically from u(0) = a,
-- for a = 1 and a = 2, and draw 1/u (a straight line of slope -1) beside u (which blows up at t = 1/a).
-- Run from the repository root: lua tools/figures/ns-square-blowup-reciprocal.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local n = L.n

-- Integrate u' = u^2 with Runge-Kutta, stopping when u passes `cap`; check against a / (1 - a t).
local function solve(a, cap) -- returns the points (t, u) until u > cap
  local pts, t, u = { { 0, a } }, 0, a
  while u < cap do
    local h = 1e-3 / u -- shorter steps as u grows
    u = L.rk4(function(_, y) return y * y end, t, u, h)
    t = t + h
    pts[#pts + 1] = { t, u }
    local exact = a / (1 - a * t)
    assert(math.abs(u - exact) / exact < 1e-6, 'the numerical solution leaves the formula')
  end
  return pts
end

local body = {}
-- Left panel: 1/u against t for t in [0, 1.1], values in [0, 1.1].
local left = L.frame(0, 1.15, 0, 1.1, 30, 150, 20, 140)
-- Right panel: u against t, values in [0, 10].
local right = L.frame(0, 1.15, 0, 10, 190, 310, 20, 140)
local axes = {}
for _, fr in ipairs({ left, right }) do
  local ox, oy = fr(0, 0)
  local ex = fr(1.15, 0)
  axes[#axes + 1] = L.path({ { ox, oy }, { ex, oy } })
  axes[#axes + 1] = L.path({ { ox, oy }, { ox, 20 } })
end
body[#body + 1] = '<g class="arrow"><path d="' .. table.concat(axes, ' ') .. '"/></g>'

local curves, asym, labels = {}, {}, {}
for _, a in ipairs({ 1, 2 }) do
  local pts = solve(a, 1000)
  local lp, rp = {}, {}
  local last = -1
  for i, p in ipairs(pts) do
    if p[1] - last > 0.005 or i == #pts then
      last = p[1]
      lp[#lp + 1] = { left(p[1], 1 / p[2]) }
      if p[2] <= 10 then rp[#rp + 1] = { right(p[1], p[2]) } end
    end
  end
  curves[#curves + 1] = '<g class="arrow"><path d="' .. L.path(lp) .. '"/><path d="' .. L.path(rp) .. '"/></g>'
  -- name each curve where it ends on the right
  local ex, ey = table.unpack(rp[#rp])
  labels[#labels + 1] = L.text(ex - 4, ey + 12, 'a=' .. a, 'end')
  -- the time 1/a, where 1/u reaches 0 and u has no value
  local x0, y0 = right(1 / a, 0)
  local _, ytop = right(1 / a, 10)
  asym[#asym + 1] = '<path d="M' .. n(x0) .. ' ' .. n(y0) .. ' V' .. n(ytop) .. '"/>'
  local lx, ly = left(1 / a, 0)
  labels[#labels + 1] = L.text(lx, ly + 15, a == 1 and '1' or '½', 'middle')
  labels[#labels + 1] = L.text(x0, y0 + 15, a == 1 and '1' or '½', 'middle')
end
body[#body + 1] = '<g class="dashed">' .. table.concat(asym) .. '</g>'
for _, c in ipairs(curves) do body[#body + 1] = c end
body[#body + 1] = table.concat(labels)
local lx, ly = left(0, 1)
body[#body + 1] = L.text(lx - 6, ly + 4, '1', 'end')
lx, ly = left(0, 0.5)
body[#body + 1] = L.text(lx - 6, ly + 4, '½', 'end')
body[#body + 1] = L.text(90, 172, '1/u falls at rate 1', 'middle') .. L.text(250, 172, 'u = a/(1 − at)', 'middle')
body[#body + 1] = L.text(160, 145, 't', 'middle') .. L.text(316, 145, 't', 'end')

L.write('ns-square-blowup-reciprocal', 320, 182,
  'Two panels with time across. On the left, 1 over u for the starting values a = 1 and a = 2: ' ..
  'straight lines that fall with slope minus 1 from 1 over a and reach zero at times 1 and one half. ' ..
  'On the right, u itself for the same two starts: it rises without bound as time approaches 1 and one half, marked by vertical dashed lines.',
  body,
  'Solutions of u′ = u² computed step by step from u(0) = 1 and u(0) = 2. Upside down they are straight lines; where 1/u reaches zero, u blows up.')
