-- The step "Fractions are another matter" of lean/explain/anning-erdos.md: the points pt n of lean/LeanBoard/Anning/Test.lean, on the circle
-- with radius 1. With m = n + 2 the point stands at twice the angle whose tangent is 2m / (m^2 - 1).
-- Run from the repository root: lua tools/figures/anning-erdos-circle.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local function gcd(a, b) while b ~= 0 do a, b = b, a % b end; return a end
local function pt(n) local m = n + 2; local co, si = (m * m - 1) / (m * m + 1), 2 * m / (m * m + 1); return co * co - si * si, 2 * co * si end
-- the distance of two of the points as a fraction in lowest terms (dist_pt_eq)
local function distance(i, j)
  local a, b = i + 2, j + 2
  local p, q = math.abs(4 * (a * (b * b - 1) - (a * a - 1) * b)), (a * a + 1) * (b * b + 1)
  local x, y = pt(i); local u, v = pt(j)
  assert(math.abs(math.sqrt((x - u) ^ 2 + (y - v) ^ 2) - p / q) < 1e-12)
  local g = gcd(p, q); return p // g, q // g
end
local SHOW, NAMED = 60, 3
local cx, cy, R = 150, 128, 104
local body = { ('<circle cx="%d" cy="%d" r="%d" style="fill:none;stroke:var(--line)"/>'):format(cx, cy, R) }
local function at(n) local x, y = pt(n); return cx + R * x, cy - R * y end
local names, whole = {}, 1
for i = 0, NAMED - 1 do for j = i + 1, NAMED - 1 do
  local p, q = distance(i, j)
  whole = whole // gcd(whole, q) * q
  names[#names + 1] = { i = i, j = j, p = p, q = q }
  local x, y = at(i); local u, v = at(j)
  body[#body + 1] = ('<g class="arrow"><path d="%s"/></g>'):format(L.path({ { x, y }, { u, v } }))
end end
for n = 0, SHOW - 1 do local x, y = at(n); body[#body + 1] = ('<circle cx="%s" cy="%s" r="%s" style="fill:var(--ink)"/>'):format(L.n(x), L.n(y), n < NAMED and '4' or '2') end
for n = 0, NAMED - 1 do local x, y = at(n); body[#body + 1] = L.text(cx + (x - cx) * 1.13, cy + (y - cy) * 1.13 + 5, ('ABC'):sub(n + 1, n + 1), 'middle') end
local said = {}
for i, d in ipairs(names) do
  local a, b = ('ABC'):sub(d.i + 1, d.i + 1), ('ABC'):sub(d.j + 1, d.j + 1)
  said[i] = ('%s to %s is %d/%d'):format(a, b, d.p, d.q)
  body[#body + 1] = L.text(cx - 88 + (i - 1) * 0, cy + 6 + 22 * (i - 1), ('%s%s = %d/%d'):format(a, b, d.p, d.q))
end
print(whole, table.concat(said, ', '))
local big = {}
for i, d in ipairs(names) do big[i] = tostring(d.p * whole // d.q) end
L.write('anning-erdos-circle', 300, 244,
  ('A circle with %d dots on its upper half. They crowd together towards the right end. Three of them are named A, B and C and joined: %s.'):format(SHOW, table.concat(said, ', ')),
  body,
  ('Points on a circle with the radius 1, computed. All their distances are fractions, and the points go on without end towards the right. Make the circle %d times as large: then the distances of A, B and C are %s, %s and %s. For more points a larger circle is needed, and no circle is large enough for all of them.'):format(whole, big[1], big[2], big[3]))
