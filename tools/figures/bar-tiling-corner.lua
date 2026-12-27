-- The step "Cut off strips, look at the corner" of lean/explain/bar-tiling.md: the 6 by 6 board cut as in cut_strips of Bars/Colours.lean, and the
-- corners with 2 by 2 squares (k = 4) and 3 by 4 squares (k = 5). Run from the repository root: lua tools/figures/bar-tiling-corner.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local U, body = 24, {}
local function square(x, y, i, op) 
  body[#body + 1] = ('<rect x="%d" y="%d" width="%d" height="%d" style="fill:var(--ink);fill-opacity:%s;stroke:var(--ink)"/>'):format(x, y, U, U, op)
  body[#body + 1] = L.text(x + U / 2, y + 17, tostring(i), 'middle')
end
-- the board: 4 columns on the right, 4 rows below, a corner of 2 by 2
local strip = { [0] = 0, 0, 0, 0 }
for r = 0, 5 do for c = 0, 5 do local i = (r + c) % 4
  if r < 2 and c < 2 then square(8 + U * c, 8 + U * r, i, '.3') else
    strip[i] = strip[i] + 1; square(8 + U * c + (c >= 2 and 8 or 0), 8 + U * r + ((c < 2 and r >= 2) and 8 or 0), i, '0') end
end end
for i = 0, 3 do assert(strip[i] == 8) end
-- a corner with s = 3 rows and t = 4 columns, for bars of 5
local n = { [0] = 0, 0, 0, 0, 0 }
for r = 0, 2 do for c = 0, 3 do local i = (r + c) % 5; n[i] = n[i] + 1; square(202 + U * c, 44 + U * r, i, i == 3 and '.3' or '0') end end
assert(n[3] == 3 and n[4] == 2)
body[#body + 1] = L.text(84, 182, 'bars of 4', 'middle'); body[#body + 1] = L.text(250, 182, 'bars of 5', 'middle')
L.write('bar-tiling-corner', 312, 192, 'Left, the board with 6 rows and 6 columns. Four columns are cut off on the right, and four rows below. A grey corner with two rows and two columns is left, with the colours 0, 1 and 1, 2. Right, a corner with three rows and four columns and five colours. Colour 3 is in every row, colour 4 only in the second and in the third row.', body,
  'Left: together the two strips have each of the four colours 8 times. The grey corner has the colour 1 twice and the colour 3 never. Right: a larger corner, for bars of 5. The colour 3 is in every row. The colour 4 is not in the first one.')
