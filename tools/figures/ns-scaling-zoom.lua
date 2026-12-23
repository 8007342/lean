-- The step "Every term gets the same factor" of lean/explain/ns-scaling.md: what u_l(t, x) = l u(l^2 t, l x) does to a flow.
-- The flow is the swirl u(x) = (-x2, x1) e^(-|x|^2) in the plane (it has no divergence); its speed at distance r from the
-- centre is r e^(-r^2). With l = 2 the swirl is half as wide and twice as fast.
-- Run from the repository root: lua tools/figures/ns-scaling-zoom.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')

local l = 2
local speed = function(r) return r * math.exp(-r * r) end
local scaled = function(r) return l * speed(l * r) end

-- the divergence of the swirl is 0: check it by central differences at a few points
local function u(x, y) local e = math.exp(-(x * x + y * y)); return -y * e, x * e end
for _, p in ipairs({ { 0.3, 0.7 }, { -1.1, 0.4 }, { 0.9, -0.8 } }) do
  local h = 1e-5
  local div = (u(p[1] + h, p[2]) - u(p[1] - h, p[2])) / (2 * h)
    + (select(2, u(p[1], p[2] + h)) - select(2, u(p[1], p[2] - h))) / (2 * h)
  assert(math.abs(div) < 1e-8, 'the swirl has a divergence')
end

local fr = L.frame(0, 2.4, 0, 0.95, 40, 300, 26, 150)
local function curve(f)
  local pts = {}
  for i = 0, 240 do local r = 2.4 * i / 240; pts[#pts + 1] = { fr(r, f(r)) } end
  return pts
end
local body = {}
local ox, oy = fr(0, 0)
local ex = fr(2.4, 0)
body[#body + 1] = '<g class="arrow"><path d="' .. L.path({ { ox, 22 }, { ox, oy }, { ex, oy } }) .. '"/>'
  .. '<path d="' .. L.path(curve(speed)) .. '"/></g>'
body[#body + 1] = '<g class="arrow dashed"><path d="' .. L.path(curve(scaled)) .. '"/></g>'
-- the two peaks: at r = 1/sqrt 2 and at half that, the second twice as high
local r1 = 1 / math.sqrt(2)
local px, py = fr(r1, speed(r1))
local qx, qy = fr(r1 / l, scaled(r1 / l))
body[#body + 1] = '<g class="dot"><circle cx="' .. L.n(px) .. '" cy="' .. L.n(py) .. '" r="3.5"/><circle cx="'
  .. L.n(qx) .. '" cy="' .. L.n(qy) .. '" r="3.5"/></g>'
body[#body + 1] = L.text(px + 8, py - 6, 'u') .. L.text(qx + 8, qy, 'uℓ, ℓ = 2')
body[#body + 1] = L.text(fr(r1, 0), oy + 15, '0.71', 'middle') .. L.text(fr(r1 / l, 0), oy + 15, '0.35', 'middle')
body[#body + 1] = L.text(ox - 5, py + 4, L.n(speed(r1), 2), 'end') .. L.text(ox - 5, qy + 4, L.n(scaled(r1 / l), 2), 'end')
body[#body + 1] = L.text(300, oy + 15, 'distance r', 'end') .. L.text(ox + 6, 14, 'speed')

L.write('ns-scaling-zoom', 320, 172,
  'The speed of a swirl against the distance from its centre. The solid curve, for u, peaks at 0.43 at distance 0.71. ' ..
  'The dashed curve, for u sub l with l = 2, peaks twice as high, at 0.86, at half the distance, 0.35.',
  body,
  'The swirl u(x) = (−x₂, x₁)e^(−|x|²) and its rescaled copy with ℓ = 2: half as wide and twice as fast. Time runs four times as fast as well.')
