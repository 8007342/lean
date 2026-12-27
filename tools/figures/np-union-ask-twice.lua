-- The step "And for quick answers first" of lean/explain/np-union.md: P_inter in Intersection.lean on three strings. A asks "is there a 1 in the
-- string?", B asks "is there a 0 in it?" (has_mem_P and inter_new in UnionAttack.lean). The fixed string for which B says no is 1.
-- Run from the repository root: lua tools/figures/np-union-ask-twice.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local function A(x) return x:find('1') ~= nil end
local function B(x) return x:find('0') ~= nil end
local x0, body, said = '1', {}, {}
assert(not B(x0))
local function yes(v) return v and 'yes' or 'no' end
local C = { 30, 92, 180, 272 }
for i, s in ipairs({ 'string', 'A says', 'B is asked about', 'B says' }) do body[#body + 1] = L.text(C[i], 16, s, 'middle') end
local function box(x, y, w)
  for i = 1, #w do local X = x - 11 * #w + 22 * (i - 1)
    body[#body + 1] = ('<g class="arrow"><path d="M%d %d h22 v24 h-22 Z"/></g>'):format(X, y); body[#body + 1] = L.text(X + 11, y + 17, w:sub(i, i), 'middle') end
end
for i, x in ipairs({ '10', '11', '00' }) do
  local y, z = 30 + 42 * (i - 1), A(x) and x or x0
  assert(B(z) == (A(x) and B(x)))
  box(C[1], y, x); body[#body + 1] = L.text(C[2], y + 17, yes(A(x)), 'middle'); box(C[3], y, z); body[#body + 1] = L.text(C[4], y + 17, yes(B(z)), 'middle')
  body[#body + 1] = ('<g class="arrow"><path d="M116 %d H146"/><path d="%s"/></g>'):format(y + 12, L.head(146, y + 12, 1, 0))
  said[#said + 1] = ('For %s A says %s. B is asked about %s and says %s.'):format(x, yes(A(x)), z, yes(B(z)))
end
L.write('np-union-ask-twice', 310, 146, table.concat(said, ' '), body,
  'A asks: is there a 1 in the string? B asks: is there a 0 in it? If A says no, B is asked about 1, where it says no. So the last answer is a yes only for 10, the string with both.')
