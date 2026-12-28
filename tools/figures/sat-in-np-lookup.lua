-- The values of the four literals under the certificate 10 01 00. For lean/explain/sat-in-np.md.
-- Run from the repository root: lua tools/figures/sat-in-np-lookup.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L, F, S = require('ns_lib'), require('np_complete_fast_lib'), require('sat_in_np_lib')

local w = '100100' -- lists only z
local n = #S.encode(S.formula) / 2 + #S.items(w)
assert(n == 18 and 5 * n * n + 10 * n + 5 == 1805) -- the limit of lookInPolyTime
local body = { F.mid(160, 18, 'the list of true variables: z'), F.mid(44, 46, 'literal'), F.mid(150, 46, 'in the list?'), F.mid(238, 46, 'literal is') }
local y, said = 54, {}
for i, c in ipairs(S.formula) do
  for _, l in ipairs(c) do
    local v = S.value(w, l)
    said[#said + 1] = S.word(l) .. ' is ' .. (v and 'true' or 'false')
    body[#body + 1] = F.box(8, y, 72, 28) .. F.mid(44, y + 19, S.word(l)) .. F.line(84, y + 14, 112, y + 14)
      .. F.mid(150, y + 19, l[1] .. ': ' .. (S.chosen(w, S.names[l[1]]) and 'yes' or 'no')) .. F.line(184, y + 14, 206, y + 14)
      .. F.box(210, y, 56, 28, not v) .. F.mid(238, y + 19, v and 'true' or 'false')
    y = y + 32
  end
  assert(S.clause(w, c))
  body[#body + 1] = L.text(8, y + 14, 'clause ' .. i .. ' has a true literal'); y = y + 28
end
L.write('sat-in-np-lookup', 320, 240, 'The list holds only z. ' .. table.concat(said, '. ') .. '. Both clauses have a true literal.', body,
  'The example with the certificate 10 01 00. For each literal the machine looks for the variable in the list. “not y” is true, because y is not in the list.')
