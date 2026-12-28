-- Five certificates for the example, read as the checker reads them. For lean/explain/sat-in-np.md.
-- Run from the repository root: lua tools/figures/sat-in-np-certificates.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L, F, S = require('ns_lib'), require('np_complete_fast_lib'), require('sat_in_np_lib')

local list = { { '', 'nothing' }, { '1001', 'y' }, { '0110', '(empty name)' }, { '100100', 'z' }, { '01100100', 'z' } }
local want = { ['nothing'] = '', y = 'y', z = 'z', ['(empty name)'] = 'e' }
local body, right = { L.text(4, 16, 'certificate'), L.text(100, 16, 'true: only'), F.mid(228, 16, 'clauses'), F.mid(296, 16, 'accepted') }, {}
for i, c in ipairs(list) do
  local y, w = 26 + (i - 1) * 32, c[1]
  local got = (S.chosen(w, '0') and 'x' or '') .. (S.chosen(w, '1') and 'y' or '') .. (S.chosen(w, '10') and 'z' or '') .. (S.chosen(w, '') and 'e' or '')
  assert(got == want[c[2]], w .. ' lists ' .. got)
  local a, b = S.clause(w, S.formula[1]), S.clause(w, S.formula[2])
  right[#right + 1] = a and b and 'yes' or 'no'
  body[#body + 1] = L.text(4, y + 19, w == '' and '(empty)' or (w:gsub('..', '%0 '))) .. L.text(100, y + 19, c[2])
    .. F.mid(228, y + 19, (a and 'true' or 'false') .. ', ' .. (b and 'true' or 'false')) .. F.box(274, y, 44, 26, not (a and b)) .. F.mid(296, y + 18, right[#right])
end
assert(table.concat(right, ' ') == 'no no no yes yes')
L.write('sat-in-np-certificates', 324, 190,
  'Five certificates. The empty one lists nothing and is not accepted. 10 01 lists only y and is not accepted. 01 10 lists only the empty name and is not accepted. 10 01 00 lists only z and is accepted. 01 10 01 00 lists only z as well: the first two bits are ignored.',
  body, 'Five certificates for the same formula. In the last one the bits 01 stand before the first mark, so they are ignored. The formula is true only if both clauses are true.')
