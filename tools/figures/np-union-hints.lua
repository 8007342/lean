-- The step "One more bit for or" of lean/explain/np-union.md: a hint 10 for A and a hint 1 for B, and the hints for "A or B" and "A and B"
-- (branchVerifier in Union.lean, mix in Intersection.lean).
-- Run from the repository root: lua tools/figures/np-union-hints.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local u, v, body = '10', '1', {}
local function row(x, y, w, new)
  for i = 1, #w do
    local X = x + 24 * (i - 1)
    if new(i) then body[#body + 1] = ('<rect x="%d" y="%d" width="24" height="24" style="fill:var(--ink);fill-opacity:.18"/>'):format(X, y) end
    body[#body + 1] = ('<g class="arrow"><path d="M%d %d h24 v24 h-24 Z"/></g>'):format(X, y)
    body[#body + 1] = L.text(X + 12, y + 17, w:sub(i, i), 'middle')
  end
end
local mix = u:gsub('.', '0%0') .. v:gsub('.', '1%0')
assert(#mix == 2 * #u + 2 * #v and mix == '010011')
local function none() return false end
local function first(i) return i == 1 end
row(120, 8, u, none); body[#body + 1] = L.text(108, 25, 'for A', 'end')
row(230, 8, v, none); body[#body + 1] = L.text(220, 25, 'for B', 'end')
body[#body + 1] = L.text(108, 77, 'for “A or B”', 'end')
row(120, 60, '0' .. u, first); body[#body + 1] = L.text(202, 77, 'or'); row(230, 60, '1' .. v, first)
body[#body + 1] = L.text(108, 129, 'for “A and B”', 'end')
row(120, 112, mix, function(i) return i % 2 == 1 end)
L.write('np-union-hints', 310, 144,
  ('Rows of boxes with bits. A hint for A is %s and a hint for B is %s. For A or B the hint is 0%s or 1%s. For A and B it is %s. The bits that are new have a grey ground.'):format(u, v, u, v, mix),
  body,
  'The new bits have a grey ground. For “or”, one bit at the front says whose hint follows. For “and”, each bit of both hints gets a mark, 0 for A and 1 for B.')
