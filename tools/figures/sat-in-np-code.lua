-- The example formula as signs and as bits. For lean/explain/sat-in-np.md.
-- Run from the repository root: lua tools/figures/sat-in-np-code.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L, F, S = require('ns_lib'), require('np_complete_fast_lib'), require('sat_in_np_lib')

local body, count = {}, 0
for i, c in ipairs(S.formula) do
  local y, x = 24 + (i - 1) * 84, 4
  for j, s in ipairs(S.signs(c)) do
    count = count + 1
    body[#body + 1] = F.box(x, y, 32, 28, s == ',' or s == ';') .. F.mid(x + 16, y + 19, s) .. F.mid(x + 16, y + 46, S.bits[s])
    x = x + 38
  end
  x = 4
  for _, l in ipairs(c) do
    local w = 38 * (#S.names[l[1]] + 2)
    body[#body + 1] = F.mid(x + w / 2 - 3, y - 8, S.word(l)); x = x + w
  end
end
assert(count == 15 and #S.encode(S.formula) == 30)
L.write('sat-in-np-code', 312, 160,
  'Two rows of signs. The first clause, x or not y: 0, 1, end of a literal, 1, 0, end of a literal, end of the clause. The second clause, y or z: 1, 1, end of a literal, 1, 0, 1, end of a literal, end of the clause. Under each sign stand its two bits.',
  body, 'The code of “(x or not y) and (y or z)”. A comma ends a literal, and a semicolon ends a clause. Below each sign are its two bits: 15 signs, 30 bits.')
