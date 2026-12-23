-- The step "The curl of each term" of lean/explain/ns-enstrophy-plane.md: why the plane differs from space.
-- Left, a swirl in the plane: its vorticity points out of the page and nothing depends on the third coordinate, so the
-- stretching term (omega . grad) v = omega_3 d_3 v is 0, and the vorticity of each bit of fluid is only carried along.
-- Right, space: a vortex tube along the z axis in the straining flow U = (-x/2, -y/2, z), which has no divergence.
-- Bits of fluid move by x' = U(x) (solved step by step); along the tube the vorticity obeys omega' = (omega . grad) U
-- = omega. After time ln 2 the tube is twice as long, sqrt 2 times thinner, and spins twice as fast.
-- Run from the repository root: lua tools/figures/ns-enstrophy-plane-stretching.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')

local function U(x, z) return -x / 2, z end -- the (x, z) components of the strain; the y component is -y/2
assert(-1 / 2 - 1 / 2 + 1 == 0) -- its divergence
local T, steps = math.log(2), 1000
local h = T / steps
local function move(x, z)
  for _ = 1, steps do
    x = L.rk4(function(_, s) return (U(s, 0)) end, 0, x, h)
    z = L.rk4(function(_, s) return select(2, U(0, s)) end, 0, z, h)
  end
  return x, z
end
local w = 1
for _ = 1, steps do w = L.rk4(function(_, s) return s end, 0, w, h) end -- omega' = gamma omega with gamma = dU3/dz = 1
local r0, z0 = 0.5, 0.5
local r1, z1 = move(r0, z0)
assert(math.abs(w - 2) < 1e-9 and math.abs(z1 - 2 * z0) < 1e-9)
assert(math.abs(w * r1 * r1 - r0 * r0) < 1e-9) -- the circulation omega * pi r^2 of the tube is kept

local body = {}
-- left panel: streamlines of the swirl (circles) with arrowheads turning anticlockwise, vorticity out of the page
local lc = L.frame(-1.2, 1.2, -1.2, 1.2, 12, 148, 22, 158)
local circles, heads = {}, {}
for _, r in ipairs({ 0.4, 0.75, 1.1 }) do
  local pts = {}
  for k = 0, 72 do local a = 2 * math.pi * k / 72; pts[#pts + 1] = { lc(r * math.cos(a), r * math.sin(a)) } end
  circles[#circles + 1] = L.path(pts, true)
  local X, Y = lc(r, 0)
  heads[#heads + 1] = L.head(X, Y, 0, -1, 6)
end
local cx, cy = lc(0, 0)
body[#body + 1] = '<g class="arrow"><path d="' .. table.concat(circles, ' ') .. ' ' .. table.concat(heads, ' ') .. '"/></g>'
body[#body + 1] = '<g class="arrow"><path d="M' .. L.n(cx - 7) .. ' ' .. L.n(cy) .. ' A7 7 0 1 0 ' .. L.n(cx + 7) .. ' ' .. L.n(cy) .. ' A7 7 0 1 0 ' .. L.n(cx - 7) .. ' ' .. L.n(cy) .. '"/></g>'
body[#body + 1] = '<g class="dot"><circle cx="' .. L.n(cx) .. '" cy="' .. L.n(cy) .. '" r="2.5"/></g>'
body[#body + 1] = L.text(80, 14, 'plane', 'middle') .. L.text(80, 176, '(ω·∇)v = 0', 'middle') .. L.text(80, 194, 'ω only carried', 'middle')

-- right panel: side view (x across, z up) of the tube before (dashed) and after (solid), and the strain
local rc = L.frame(-1.2, 1.2, -1.2, 1.2, 172, 308, 22, 158)
local function rect(r, z)
  return L.path({ { rc(-r, -z) }, { rc(r, -z) }, { rc(r, z) }, { rc(-r, z) } }, true)
end
body[#body + 1] = '<path class="s1" d="' .. rect(r1, z1) .. '"/>'
body[#body + 1] = '<g class="arrow dashed"><path d="' .. rect(r0, z0) .. '"/></g>'
local strain = {}
for _, p in ipairs({ { -0.95, 0.25 }, { 0.95, 0.25 }, { -0.95, -0.25 }, { 0.95, -0.25 }, { -0.5, 0.95 }, { 0.5, 0.95 }, { -0.5, -0.95 }, { 0.5, -0.95 } }) do
  local ux, uz = U(p[1], p[2])
  local s = 0.28
  local X0, Y0 = rc(p[1], p[2])
  local X1, Y1 = rc(p[1] + s * ux, p[2] + s * uz)
  strain[#strain + 1] = L.path({ { X0, Y0 }, { X1, Y1 } }) .. ' ' .. L.head(X1, Y1, X1 - X0, Y1 - Y0, 5)
end
local ax, ay = rc(0, -z1 + 0.15)
local bx, by = rc(0, z1 - 0.15)
body[#body + 1] = '<g class="arrow"><path d="' .. L.path({ { rc(-r1, -z1) }, { rc(r1, -z1) }, { rc(r1, z1) }, { rc(-r1, z1) } }, true)
  .. ' ' .. table.concat(strain, ' ') .. ' M' .. L.n(ax) .. ' ' .. L.n(ay) .. ' L' .. L.n(bx) .. ' ' .. L.n(by) .. ' ' .. L.head(bx, by, 0, -1, 6) .. '"/></g>'
body[#body + 1] = L.text(240, 14, 'space', 'middle') .. L.text(240, 176, '(ω·∇)v = ω', 'middle') .. L.text(240, 194, 'ω → ' .. L.n(w, 2) .. 'ω', 'middle')

L.write('ns-enstrophy-plane-stretching', 320, 202,
  'Two panels. On the left, the plane: circular streamlines of a swirl, with its vorticity pointing straight out of the page at the centre; ' ..
  'nothing varies in that direction, so the stretching term is zero and the vorticity is only carried along. On the right, space, seen from the side: ' ..
  'a vortex tube, dashed, in a flow that squeezes it from the sides and pulls it up and down. Later the tube, solid, is twice as long and thinner, and its vorticity has doubled.',
  body,
  'Vortex stretching. In space a straining flow pulls a vortex tube longer and it spins faster: here, after time ln 2, twice as fast. In the plane the vorticity points out of the page, nothing can stretch it, and the term is 0.')
