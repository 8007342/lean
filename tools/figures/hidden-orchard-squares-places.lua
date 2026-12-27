-- The step "How far out is the square?" of lean/explain/hidden-orchard-squares.md: the four primes 2, 3, 5, 7 go to the four trees of a 2 by 2
-- square in all 24 ways. For each way the Chinese remainder theorem gives one place (x, y) with x and y from 1 to 210.
-- Run from the repository root: lua tools/figures/hidden-orchard-squares-places.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local function gcd(a, b) while b ~= 0 do a, b = b, a % b end; return a end
-- the number z from 1 to 210 with p | z and q | z + 1
local function place(p, q)
  local found
  for z = 1, 210 do if z % p == 0 and (z + 1) % q == 0 then assert(not found or p * q < 210); found = found or z end end
  return assert(found)
end
local P, spots, nearest = { 2, 3, 5, 7 }, {}, nil
for a = 1, 4 do for b = 1, 4 do for c = 1, 4 do
  if a ~= b and a ~= c and b ~= c then
    local d = 10 - a - b - c
    -- the primes of the trees (x, y), (x, y + 1), (x + 1, y), (x + 1, y + 1)
    local x, y = place(P[a] * P[b], P[c] * P[d]), place(P[a] * P[c], P[b] * P[d])
    for i = 0, 1 do for j = 0, 1 do assert(gcd(x + i, y + j) > 1) end end
    spots[#spots + 1] = { x, y }
    if a == 1 and b == 2 and c == 3 then spots.first = { x, y } end
    if not nearest or x * x + y * y < nearest[1] ^ 2 + nearest[2] ^ 2 then nearest = { x, y } end
  end
end end end
assert(#spots == 24)
assert(math.min(nearest[1], nearest[2]) == 14 and math.max(nearest[1], nearest[2]) == 20)
local at = L.frame(0, 210, 0, 210, 44, 254, 16, 226)
local body, x0, y0 = {}, at(0, 0)
local x1, y1 = at(210, 210)
body[1] = ('<g class="arrow dashed"><path d="%s"/></g>'):format(L.path({ { x0, y1 }, { x1, y1 }, { x1, y0 } }))
body[2] = ('<g class="arrow"><path d="%s"/></g>'):format(L.path({ { x0, y1 }, { x0, y0 }, { x1, y0 } }))
for _, s in ipairs(spots) do local x, y = at(s[1], s[2]); body[#body + 1] = ('<circle cx="%s" cy="%s" r="3.5" style="fill:var(--ink)"/>'):format(L.n(x), L.n(y)) end
local nx, ny = at(14, 20)
local mx, my = at(20, 14)
body[#body + 1] = ('<circle cx="%s" cy="%s" r="10" style="fill:none;stroke:var(--ink)"/>'):format(L.n((nx + mx) / 2), L.n((ny + my) / 2))
local fx, fy = at(spots.first[1], spots.first[2])
body[#body + 1] = ('<circle cx="%s" cy="%s" r="8" style="fill:none;stroke:var(--ink);stroke-dasharray:3 2"/>'):format(L.n(fx), L.n(fy))
body[#body + 1] = L.text(x0 - 6, y0 + 5, '0', 'end'); body[#body + 1] = L.text(x0 - 6, y1 + 5, '210', 'end')
body[#body + 1] = L.text(x0, y0 + 18, '0', 'middle'); body[#body + 1] = L.text(x1, y0 + 18, '210', 'middle')
print(spots.first[1], spots.first[2])
table.sort(spots, function(s, t) return s[1] ^ 2 + s[2] ^ 2 < t[1] ^ 2 + t[2] ^ 2 end)
for i = 1, 6 do io.write('(', spots[i][1], ',', spots[i][2], ') ') end print()
L.write('hidden-orchard-squares-places', 290, 250,
  ('A square field from 0 to 210 in both directions, with 24 dots spread over it. Two dots close together near the lower left corner have a ring: (14, 20) and (20, 14). The dot at (%d, %d) has a dashed ring.'):format(spots.first and spots.first[1] or 0, spots.first and spots.first[2] or 0),
  body,
  ('Where can the square stand? The primes 2, 3, 5 and 7 go to its four trees in 24 ways, and each way gives one place, computed. You stand at the lower left corner. The full ring marks (14, 20) and (20, 14), the nearest hidden squares of all. The dashed ring marks (%d, %d), the place for the table above.'):format(spots.first[1], spots.first[2]))
