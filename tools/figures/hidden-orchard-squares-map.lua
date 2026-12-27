-- The step "When is a tree hidden?" of lean/explain/hidden-orchard-squares.md: all trees (x, y) with x and y from 1 to 40. A tree is hidden exactly
-- if x and y have a common divisor above 1. All hidden 2 by 2 squares are framed.
-- Run from the repository root: lua tools/figures/hidden-orchard-squares-map.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local function gcd(a, b) while b ~= 0 do a, b = b, a % b end; return a end
local N, S = 40, 6.8
local function X(x) return 18 + S * x end
local function Y(y) return 292 - S * y end
local hidden, seen, rows = {}, 0, {}
for x = 1, N do hidden[x] = {} for y = 1, N do
  -- by the definition: a nearer tree (a, b) with a / b = x / y
  local h = false
  for a = 1, x - 1 do if a * y % x == 0 and a * y // x > 0 then h = true end end
  assert(h == (gcd(x, y) > 1))
  hidden[x][y] = h
  if not h then seen = seen + 1 else rows[#rows + 1] = ('M%s %s h4 v4 h-4 z'):format(L.n(X(x) - 2), L.n(Y(y) - 2)) end
end end
local squares = {}
for x = 1, N - 1 do for y = 1, N - 1 do
  if hidden[x][y] and hidden[x + 1][y] and hidden[x][y + 1] and hidden[x + 1][y + 1] then squares[#squares + 1] = { x, y } end
end end
table.sort(squares, function(a, b) local p, q = a[1] ^ 2 + a[2] ^ 2, b[1] ^ 2 + b[2] ^ 2; if p ~= q then return p < q end; return a[1] < b[1] end)
assert(squares[1][1] == 14 and squares[1][2] == 20 and squares[2][1] == 20 and squares[2][2] == 14)
local said = {} for i, s in ipairs(squares) do said[i] = '(' .. s[1] .. ', ' .. s[2] .. ')' end
print(#squares, table.concat(said, ' '), seen, N * N, seen / (N * N))
local body = { '<path style="fill:var(--ink)" d="' .. table.concat(rows, ' ') .. '"/>' }
for i = 1, #squares do local s = squares[i]
  body[#body + 1] = ('<rect style="fill:none;stroke:var(--ac);stroke-width:2" x="%s" y="%s" width="%s" height="%s"/>'):format(L.n(X(s[1]) - 4.5), L.n(Y(s[2] + 1) - 4.5), L.n(S + 9), L.n(S + 9))
end
body[#body + 1] = ('<circle cx="%s" cy="%s" r="3.5" style="fill:none;stroke:var(--ink)"/>'):format(L.n(X(0)), L.n(Y(0)))
body[#body + 1] = L.text(X(0) + 8, Y(0) + 12, 'you')
L.write('hidden-orchard-squares-map', 300, 308,
  ('An orchard from above, with %d trees along each side. Only the hidden trees are drawn. They lie in rows with gaps. %d squares of four hidden trees have a frame. Two of them are nearest to you: (14, 20) and (20, 14).'):format(N, #squares),
  body,
  ('Every small square is a hidden tree. The empty places are the trees you can see, %d of %d. Each frame holds four hidden trees that form a square. The nearest two start at (14, 20) and at (20, 14).'):format(seen, N * N))
