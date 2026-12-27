-- The step "Ten numbers and six primes" of lean/explain/bonse.md: next_prime_lt in Inequality.lean for n = 10, k = 4. The numbers 210 j - 1 for
-- j = 1 to 10, and which of the primes 11 to 29 divides which. Run from the repository root: lua tools/figures/bonse-holes.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local A, Q, body, said, used, free = 210, { 11, 13, 17, 19, 23, 29 }, {}, {}, {}, {}
body[#body + 1] = L.text(44, 16, 'j', 'middle'); body[#body + 1] = L.text(104, 16, '210 · j − 1', 'middle'); body[#body + 1] = L.text(166, 16, 'divided by one of 11 to 29')
for j = 1, 10 do
  local v, y, by = A * j - 1, 22 + 21 * (j - 1), {}
  for _, p in ipairs({ 2, 3, 5, 7 }) do assert(v % p ~= 0) end
  for _, q in ipairs(Q) do if v % q == 0 then assert(not used[q]); used[q] = true; by[#by + 1] = tostring(q) end end
  if #by == 0 then free[#free + 1] = tostring(v)
    body[#body + 1] = ('<rect x="66" y="%d" width="76" height="18" style="fill:var(--ink);fill-opacity:.2"/>'):format(y) end
  body[#body + 1] = L.text(44, y + 14, tostring(j), 'middle'); body[#body + 1] = L.text(104, y + 14, tostring(v), 'middle')
  body[#body + 1] = L.text(166, y + 14, #by > 0 and table.concat(by, ', ') or 'none')
  said[#said + 1] = ('%d: %s.'):format(v, #by > 0 and table.concat(by, ' and ') or 'none')
end
assert(#free == 6 and free[1] == '419' and not used[29])
L.write('bonse-holes', 330, 236, 'Ten numbers, and which of the primes 11, 13, 17, 19, 23 and 29 divide them. ' .. table.concat(said, ' '), body,
  'Each of the six primes from 11 to 29 divides at most one of the ten numbers. Here 29 divides none. Six numbers are left, with a grey ground. All their prime factors are 31 or larger.')
