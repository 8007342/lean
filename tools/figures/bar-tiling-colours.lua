-- The step "Four colours on the board" of lean/explain/bar-tiling.md: 6 rows and 6 columns, the square in row r and column c has the colour
-- (r + c) mod 4, as in Bars/Colours.lean. Run from the repository root: lua tools/figures/bar-tiling-colours.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local U, body, count, tone = 28, {}, { [0] = 0, 0, 0, 0 }, { [0] = '0', '.12', '.25', '.4' }
local function square(x, y, i)
  body[#body + 1] = ('<rect x="%d" y="%d" width="%d" height="%d" style="fill:var(--ink);fill-opacity:%s;stroke:var(--ink)"/>'):format(x, y, U, U, tone[i])
  body[#body + 1] = L.text(x + U / 2, y + 19, tostring(i), 'middle')
end
for r = 0, 5 do for c = 0, 5 do local i = (r + c) % 4; count[i] = count[i] + 1; square(10 + U * c, 10 + U * r, i) end end
assert(count[0] == 9 and count[1] == 10 and count[2] == 9 and count[3] == 8)
for i = 0, 3 do square(206, 17 + 40 * i, i); body[#body + 1] = L.text(244, 36 + 40 * i, count[i] .. ' times') end
L.write('bar-tiling-colours', 310, 188, 'A board with 6 rows and 6 columns. The colours 0, 1, 2 and 3 follow each other in every row and in every column. Colour 0 is there 9 times, colour 1 is there 10 times, colour 2 is there 9 times, and colour 3 is there 8 times.', body,
  'Four colours, with the numbers 0 to 3, in stripes along the diagonals. Any four squares in a line have all four colours. But the board has 9, 10, 9 and 8 squares of them.')
