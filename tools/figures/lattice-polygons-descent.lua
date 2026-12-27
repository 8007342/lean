-- The step "Seven sides and more" of lean/explain/lattice-polygons.md: the square of the side of an octagon, from 100 on, after each step.
-- Run from the repository root: lua tools/figures/lattice-polygons-descent.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local f = (2 * math.sin(math.pi / 8)) ^ 2
local s, body, said, step = 100, {}, {}, 0
local X0, Y0, H = 34, 150, 1.25
while true do
  local x, h = X0 + 27 * step, s * H
  body[#body + 1] = ('<rect x="%s" y="%s" width="19" height="%s" style="fill:%s;stroke:var(--ink)"/>'):format(L.n(x), L.n(Y0 - h), L.n(h), s < 1 and 'none' or 'var(--ink);fill-opacity:.25')
  body[#body + 1] = L.text(x + 9.5, Y0 - h - 5, L.n(s, s < 9.95 and 1 or 0), 'middle')
  body[#body + 1] = L.text(x + 9.5, Y0 + 17, tostring(step), 'middle')
  said[#said + 1] = L.n(s, 1)
  if s < 1 then break end
  s, step = s * f, step + 1
end
assert(step == 9)
body[#body + 1] = ('<g class="arrow"><path d="M%d %d H%d"/></g>'):format(X0 - 6, Y0, X0 + 27 * 9 + 26)
body[#body + 1] = L.text(X0 + 27 * 4.5 + 9, Y0 + 36, 'number of steps', 'middle')
L.write('lattice-polygons-descent', 312, 192,
  'Ten bars that fall quickly. The square of the side after 0 to 9 steps: ' .. table.concat(said, ', ') .. '.',
  body,
  'The square of the side of an octagon, computed. At the start it is 100. Each step makes the side smaller by the factor 0.765, and its square by 0.765 · 0.765, about 0.586. On graph paper it would have to be a whole number each time, and at least 1. After nine steps it is less than 1.')
