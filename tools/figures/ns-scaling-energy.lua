-- The step "What happens to the energy" of lean/explain/ns-scaling.md. The swirl u(x) = e3 x x e^(-|x|^2) (in the plane:
-- (-x2, x1) e^(-|x|^2)) and its rescaled copy u_l(x) = l u(l x) with l = 2. We draw how the energy is spread over the
-- distance r from the centre, the energy in the shell at radius r, and integrate it: the same in the plane, half in space.
-- Run from the repository root: lua tools/figures/ns-scaling-energy.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')

local l = 2
-- In space, |u|^2 = (r sin theta)^2 e^(-2 r^2); the mean of sin^2 over a sphere is 2/3. Check it.
local mean = L.simpson(function(th) return math.sin(th) ^ 3 end, 0, math.pi) / 2
assert(math.abs(mean - 2 / 3) < 1e-9)

-- the energy in the shell at radius r, for the flow with scale factor s (s = 1 is u itself)
local shell = {
  [2] = function(r, s) local v = s * (s * r) * math.exp(-(s * r) ^ 2); return 2 * math.pi * r * v * v end,
  [3] = function(r, s) local v = s * (s * r) * math.exp(-(s * r) ^ 2); return 4 * math.pi * r * r * mean * v * v end,
}

local body, said = {}, {}
for k, n in ipairs({ 2, 3 }) do
  local E1 = L.simpson(function(r) return shell[n](r, 1) end, 0, 8, 20000)
  local El = L.simpson(function(r) return shell[n](r, l) end, 0, 8, 20000)
  assert(math.abs(El / E1 - l ^ (2 - n)) < 1e-7, 'the energy does not scale by l^(2-n)')
  local top = 0
  for i = 1, 400 do local r = 2.2 * i / 400; top = math.max(top, shell[n](r, 1), shell[n](r, l)) end
  local X0 = 20 + (k - 1) * 155
  local fr = L.frame(0, 2.2, 0, top * 1.08, X0, X0 + 135, 30, 140)
  local function area(s)
    local pts = { { fr(0, 0) } }
    for i = 0, 220 do local r = 2.2 * i / 220; pts[#pts + 1] = { fr(r, shell[n](r, s)) } end
    pts[#pts + 1] = { fr(2.2, 0) }
    return pts
  end
  local a1, al = area(1), area(l)
  body[#body + 1] = '<path class="s1" d="' .. L.path(a1, true) .. '"/><path class="s2" d="' .. L.path(al, true) .. '"/>'
  table.remove(a1, 1); table.remove(a1); table.remove(al, 1); table.remove(al)
  body[#body + 1] = '<g class="arrow"><path d="' .. L.path(a1) .. '"/><path d="' .. L.path({ { X0, 30 }, { fr(0, 0) }, { X0 + 135, 140 } }) .. '"/></g>'
  body[#body + 1] = '<g class="arrow dashed"><path d="' .. L.path(al) .. '"/></g>'
  body[#body + 1] = L.text(X0 + 68, 18, n == 2 and 'plane, n = 2' or 'space, n = 3', 'middle')
  body[#body + 1] = L.text(X0 + 135, 158, 'r', 'end')
  body[#body + 1] = L.text(X0 + 68, 176, 'u: ' .. L.n(E1, 2) .. '   uℓ: ' .. L.n(El, 2), 'middle')
  said[n] = { E1, El }
end

L.write('ns-scaling-energy', 320, 186,
  'Two panels, the plane on the left and space on the right. Each shows how the energy of the swirl u, solid, and of its copy u sub l with l = 2, dashed, ' ..
  'is spread over the distance from the centre. In the plane both areas are ' .. L.n(said[2][1], 2) ..
  '. In space the area falls from ' .. L.n(said[3][1], 2) .. ' to ' .. L.n(said[3][2], 2) .. ', a half.',
  body,
  'The energy in each shell around the centre of the swirl, for u (solid) and for uℓ with ℓ = 2 (dashed); the numbers are the total energies. Zooming in keeps the energy in the plane and halves it in space.')
