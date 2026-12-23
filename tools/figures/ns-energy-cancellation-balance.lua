-- The step "Write the work as a derivative" of lean/explain/ns-energy-cancellation.md.
-- u is the cellular flow u = (sin x cos y, -cos x sin y), whose stream function is psi = sin x sin y; it has no divergence.
-- v = (phi, 0) with phi = (1 - |x - c|^2 / R^2)^3 inside the disc of radius R around c and 0 outside.
-- We draw the streamlines of u (level lines of psi), the disc where v lives, and where u . grad |v|^2 is positive or
-- negative; then integrate it: the two parts cancel.
-- Run from the repository root: lua tools/figures/ns-energy-cancellation-balance.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local pi = math.pi

local function u(x, y) return math.sin(x) * math.cos(y), -math.cos(x) * math.sin(y) end
local function psi(x, y) return math.sin(x) * math.sin(y) end
local cx, cy, R = 1.15, 1.95, 0.85
-- |v|^2 = phi^2 = q^6 with q = 1 - |x-c|^2/R^2; its gradient is 6 q^5 * (-2 (x - c) / R^2)
local function g(x, y) -- u . grad |v|^2
  local q = 1 - ((x - cx) ^ 2 + (y - cy) ^ 2) / R ^ 2
  if q <= 0 then return 0 end
  local ux, uy = u(x, y)
  local k = 6 * q ^ 5 * (-2 / R ^ 2)
  return k * (ux * (x - cx) + uy * (y - cy))
end
-- the divergence of u is 0
for _, p in ipairs({ { 0.4, 2.2 }, { 1.7, 0.3 }, { 2.9, 1.1 } }) do
  local h = 1e-5
  local d = (u(p[1] + h, p[2]) - u(p[1] - h, p[2])) / (2 * h) + (select(2, u(p[1], p[2] + h)) - select(2, u(p[1], p[2] - h))) / (2 * h)
  assert(math.abs(d) < 1e-8)
end

-- integrate the positive and the negative part over the disc (midpoint rule on a fine grid)
local N, pos, neg = 800, 0, 0
local h = 2 * R / N
for i = 0, N - 1 do
  for j = 0, N - 1 do
    local val = g(cx - R + (i + 0.5) * h, cy - R + (j + 0.5) * h) * h * h
    if val > 0 then pos = pos + val else neg = neg + val end
  end
end
assert(math.abs(pos + neg) < 1e-4 * pos, 'the two parts do not cancel')

local to = L.frame(0, pi, 0, pi, 14, 184, 14, 184)
local body = {}
-- sign regions, row by row, on a coarser grid
local M = 64
local hs = 2 * R / M
local rects = { {}, {} }
for j = 0, M - 1 do
  local y = cy - R + (j + 0.5) * hs
  local run, start = 0, nil
  local function close(i)
    if run ~= 0 then
      local X0, Y0 = to(cx - R + start * hs, y + hs / 2)
      local X1 = to(cx - R + i * hs, y)
      local t = rects[run > 0 and 1 or 2]
      t[#t + 1] = string.format('<rect x="%s" y="%s" width="%s" height="%s"/>', L.n(X0, 2), L.n(Y0, 2), L.n(X1 - X0, 2), L.n(hs / pi * 170 + 0.4, 2))
    end
  end
  for i = 0, M do
    local s = 0
    if i < M then
      local val = g(cx - R + (i + 0.5) * hs, y)
      s = val > 0 and 1 or (val < 0 and -1 or 0)
    end
    if s ~= run then close(i); run, start = s, i end
  end
end
body[#body + 1] = '<g class="s1">' .. table.concat(rects[1]) .. '</g><g class="s2">' .. table.concat(rects[2]) .. '</g>'
-- streamlines: level lines of psi
local segs = {}
for _, lv in ipairs({ 0.15, 0.4, 0.65, 0.9 }) do
  for _, s in ipairs(L.contour(psi, 0, pi, 0, pi, 60, 60, lv)) do segs[#segs + 1] = s end
end
body[#body + 1] = '<g class="arrow"><path d="' .. L.segpath(segs, to) .. '"/>'
-- arrowheads on the streamlines, along the line y = pi/2 on the right side, pointing along u
local heads = {}
for _, x in ipairs({ 2.05, 2.5, 2.95 }) do
  local ux, uy = u(x, pi / 2)
  local X, Y = to(x, pi / 2)
  heads[#heads + 1] = L.head(X, Y, ux, -uy, 6)
end
local X0, Y0 = to(0, pi)
local X1, Y1 = to(pi, 0)
body[#body + 1] = '<path d="' .. table.concat(heads, ' ') .. '"/><path d="' .. L.path({ { X0, Y0 }, { X1, Y0 }, { X1, Y1 }, { X0, Y1 } }, true) .. '"/></g>'
-- the disc where v is not zero
local disc = {}
for k = 0, 96 do local a = 2 * pi * k / 96; disc[#disc + 1] = { to(cx + R * math.cos(a), cy + R * math.sin(a)) } end
body[#body + 1] = '<g class="arrow dashed"><path d="' .. L.path(disc, true) .. '"/></g>'
body[#body + 1] = L.text(198, 60, 'where u·∇|v|²') .. L.text(198, 78, 'is > 0: ' .. L.n(pos, 2)) .. L.text(198, 96, 'is < 0: −' .. L.n(-neg, 2))
  .. L.text(198, 122, 'total: ' .. L.n(math.abs(pos + neg) < 0.005 and 0 or pos + neg, 2))
body[#body + 1] = '<rect class="s1" x="306" y="68" width="10" height="10"/><rect class="s2" x="306" y="86" width="10" height="10"/>'

L.write('ns-energy-cancellation-balance', 320, 198,
  'A square of cellular flow: closed streamlines turning around the centre of the square. A dashed circle marks the disc where the field v is not zero. ' ..
  'Inside it, one coloured part is where u dot the gradient of |v| squared is positive, total ' .. L.n(pos, 2) ..
  ', and the other where it is negative, total minus ' .. L.n(-neg, 2) .. '. The two cancel.',
  body,
  'A flow u with no divergence (its streamlines) and a field v that is zero outside the dashed circle. The integrand u·∇|v|² is positive in one part and negative in the other, and the two parts cancel exactly.')
