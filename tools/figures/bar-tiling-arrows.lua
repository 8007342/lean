-- The step "The proof on the board: arrows" of lean/explain/bar-tiling.md: powers of the fourth root of unity i, added tip to tail: 4 of them (a
-- bar) and 6 of them (a row of the 6 by 6 board). Run from the repository root: lua tools/figures/bar-tiling-arrows.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local U, body = 74, {}
local D = { [0] = { 1, 0 }, { 0, 1 }, { -1, 0 }, { 0, -1 } }
local function walk(x0, y0, n, off)
  local x, y = 0, 0
  for j = 0, n - 1 do local d = D[j % 4]; local o = j >= 4 and off or 0
    local ax, ay = x0 + U * x + o, y0 - U * y - o
    local bx, by = ax + U * d[1], ay - U * d[2]
    body[#body + 1] = ('<g class="arrow"><path d="%s"/><path d="%s"/></g>'):format(L.path({ { ax, ay }, { bx, by } }), L.head(bx, by, d[1], -d[2], 8))
    x, y = x + d[1], y + d[2]
  end
  return x, y
end
local x, y = walk(30, 108, 4, 0); assert(x == 0 and y == 0)
local a, b = walk(188, 108, 6, 9); assert(a == 1 and b == 1)
body[#body + 1] = '<circle cx="30" cy="108" r="5" style="fill:var(--ink)"/>'; body[#body + 1] = '<circle cx="188" cy="108" r="5" style="fill:var(--ink)"/>'
body[#body + 1] = ('<circle cx="%d" cy="%d" r="6" style="fill:none;stroke:var(--ink)"/>'):format(188 + U + 9, 108 - U - 9)
body[#body + 1] = L.text(67, 138, 'a bar: 4 arrows', 'middle'); body[#body + 1] = L.text(228, 138, 'a row: 6 arrows', 'middle')
L.write('bar-tiling-arrows', 310, 148, 'Left, four arrows of the same length go round a square and end where they began. Right, six such arrows go round once and then two more. They end at the opposite corner of the square.', body,
  'Each arrow is a quarter turn further than the one before. Four of them lead back to the start, the full dot. Six of them do not: they end at the ring.')
