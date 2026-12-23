-- The step "Use the square of the speed" of lean/explain/ns-ladyzhenskaya.md: why the inequality is a fact of the plane.
-- Take the bump u(x) = e^(-|x|^2) (one component of a field) and squeeze it: u_s(x) = u(s x). We compute
-- Q(s) = Int |u_s|^4 / (Int |u_s|^2 * Int |Du_s|^2) by integrating over shells, in the plane and in space.
-- In the plane Q does not depend on s, so one constant C bounds it; in space Q grows like s, and no constant does.
-- Run from the repository root: lua tools/figures/ns-ladyzhenskaya-scaling.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')

local area = { [2] = 2 * math.pi, [3] = 4 * math.pi } -- the size of the unit circle and of the unit sphere
local function I(n, f, s) -- Int over R^n of f(|x|) where f is given for the squeezed bump
  return L.simpson(function(r) return area[n] * r ^ (n - 1) * f(r, s) end, 0, 12 / s, 4000)
end
local function Q(n, s)
  local u = function(r, k) return math.exp(-(k * r) ^ 2) end
  local four = I(n, function(r, k) return u(r, k) ^ 4 end, s)
  local two = I(n, function(r, k) return u(r, k) ^ 2 end, s)
  local grad = I(n, function(r, k) return (2 * k * k * r * u(r, k)) ^ 2 end, s) -- |Du| = 2 s^2 r e^(-s^2 r^2)
  return four / (two * grad)
end
assert(math.abs(Q(2, 1) - 1 / (2 * math.pi)) < 1e-9)
assert(math.abs(Q(2, 3.7) - Q(2, 1)) < 1e-9 and math.abs(Q(3, 3) / Q(3, 1) - 3) < 1e-9)

local lg = function(x) return math.log(x, 2) end
local to = L.frame(-2, 2, lg(0.008), lg(0.6), 40, 250, 20, 150)
local body = {}
local ox, oy = to(-2, lg(0.008))
local ex = to(2, lg(0.008))
body[#body + 1] = '<g class="arrow"><path d="' .. L.path({ { ox, 16 }, { ox, oy }, { ex + 8, oy } }) .. '"/>'
local p2, p3 = {}, {}
for i = 0, 80 do
  local e = -2 + 4 * i / 80
  local s = 2 ^ e
  p2[#p2 + 1] = { to(e, lg(Q(2, s))) }
  p3[#p3 + 1] = { to(e, lg(Q(3, s))) }
end
body[#body + 1] = '<path d="' .. L.path(p2) .. '"/></g><g class="arrow dashed"><path d="' .. L.path(p3) .. '"/></g>'
local X2, Y2 = table.unpack(p2[#p2])
local X3, Y3 = table.unpack(p3[#p3])
body[#body + 1] = L.text(X2 + 6, Y2 + 16, 'plane') .. L.text(X3 + 6, Y3 - 2, 'space')
for _, e in ipairs({ -2, 0, 2 }) do
  local X = to(e, lg(0.008))
  body[#body + 1] = L.text(X, oy + 16, ({ [-2] = '¼', [0] = '1', [2] = '4' })[e], 'middle')
end
for _, q in ipairs({ 0.01, 0.05, 0.16, 0.5 }) do
  local _, Y = to(-2, lg(q))
  body[#body + 1] = L.text(ox - 5, Y + 4, L.n(q, 2), 'end')
end
body[#body + 1] = L.text(ex + 22, oy + 16, 's', 'middle') .. L.text(ox + 6, 14, 'ratio (log scale)')

L.write('ns-ladyzhenskaya-scaling', 320, 172,
  'The ratio of the integral of u to the fourth over the product of the integrals of u squared and of the derivative squared, ' ..
  'for a bump squeezed by a factor s from one quarter to 4, on logarithmic scales. In the plane the ratio is flat at ' ..
  L.n(Q(2, 1), 3) .. '. In space it grows in proportion to s, from ' .. L.n(Q(3, 0.25), 3) .. ' to ' .. L.n(Q(3, 4), 3) .. '.',
  body,
  'The bump e^(−|x|²) squeezed by a factor s. In the plane both sides of the inequality change by the same factor, so one constant works for every s; in space the left side wins by a factor s.')
