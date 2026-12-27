-- The step "The easy half" of lean/explain/bar-tiling.md: 4 rows and 6 columns with upright bars of 4 squares, and 3 rows and 2 columns with
-- one flat and two upright bars of 2 squares (Attack.mixed). Run from the repository root: lua tools/figures/bar-tiling-easy.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local U, body = 28, {}
local function board(x0, y0, a, b, k, bars)
  local seen, n = {}, 0
  for _, t in ipairs(bars) do
    for i = 0, k - 1 do local r, c = t[2] + (t[1] == 'up' and i or 0), t[3] + (t[1] == 'flat' and i or 0)
      assert(r < a and c < b and not seen[r * 100 + c]); seen[r * 100 + c] = true; n = n + 1 end
    local w, h = t[1] == 'flat' and k or 1, t[1] == 'up' and k or 1
    body[#body + 1] = ('<rect x="%d" y="%d" width="%d" height="%d" rx="7" style="fill:var(--ink);fill-opacity:%s;stroke:var(--ink)"/>'):format(x0 + U * t[3] + 3, y0 + U * t[2] + 3, U * w - 6, U * h - 6, t[1] == 'flat' and '.5' or '.18')
  end
  assert(n == a * b)
  local d = {}
  for r = 0, a do d[#d + 1] = ('M%d %d h%d'):format(x0, y0 + U * r, U * b) end
  for c = 0, b do d[#d + 1] = ('M%d %d v%d'):format(x0 + U * c, y0, U * a) end
  body[#body + 1] = '<path style="fill:none;stroke:var(--line)" d="' .. table.concat(d, ' ') .. '"/>'
end
local up = {} for c = 0, 5 do up[#up + 1] = { 'up', 0, c } end
board(12, 10, 4, 6, 4, up)
board(224, 24, 3, 2, 2, { { 'flat', 0, 0 }, { 'up', 1, 0 }, { 'up', 1, 1 } })
body[#body + 1] = L.text(96, 142, 'bars of 4', 'middle'); body[#body + 1] = L.text(252, 142, 'bars of 2', 'middle')
L.write('bar-tiling-easy', 300, 152, 'Left, a board with 4 rows and 6 columns, covered by six upright bars of 4 squares. Right, a board with 3 rows and 2 columns, covered by one flat bar of 2 squares and two upright ones.', body,
  'Left, 4 rows and 6 columns: the bars of 4 stand side by side. Right, 3 rows and 2 columns: here flat and upright bars of 2 are mixed.')
