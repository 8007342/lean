-- Strings that are no code of a formula, and some that are. For lean/explain/sat-in-np.md.
-- Run from the repository root: lua tools/figures/sat-in-np-strings.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L, F, S = require('ns_lib'), require('np_complete_fast_lib'), require('sat_in_np_lib')

-- The strings without a formula are those of the tests in SATTest.lean.
local list = { { '1' }, { '01' }, { '0110' }, { '1011' }, { '', 'no clause at all', 'yes' }, { '11', 'one empty clause', 'no' } }
local body, said = { L.text(4, 16, 'string'), L.text(80, 16, 'what it is'), F.mid(292, 16, 'SAT') }, {}
for i, c in ipairs(list) do
  local y, f = 26 + (i - 1) * 32, S.fault(c[1])
  assert((f ~= nil) == (c[2] == nil))
  local what, ans = f or c[2], c[3] or 'no'
  said[#said + 1] = (c[1] == '' and 'The empty string' or c[1]) .. ', ' .. what .. ': ' .. ans
  body[#body + 1] = L.text(4, y + 19, c[1] == '' and '(empty)' or (c[1]:gsub('..', '%0 '))) .. L.text(80, y + 19, what) .. F.box(270, y, 44, 26, ans == 'no') .. F.mid(292, y + 18, ans)
end
L.write('sat-in-np-strings', 320, 222, table.concat(said, '. ') .. '.', body,
  'The first four strings are the code of no formula, so the answer is no. The last two are formulas: one has no clause, and the other has one empty clause.')
