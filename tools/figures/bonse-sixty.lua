-- The step "Thirty, and then sixty" of lean/explain/bonse.md: all numbers between 1 and n with no common factor with n, for n = 30 and n = 60.
-- Primes stand in thin boxes. The one that is no prime has a grey ground (thirty_numbers and sixty_fails in Test.lean).
-- Run from the repository root: lua tools/figures/bonse-sixty.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local function gcd(a, b) while b ~= 0 do a, b = b, a % b end; return a end
local function prime(m) for d = 2, m - 1 do if m % d == 0 then return false end end; return m > 1 end
local body, said = {}, {}
local function rows(n, y)
  local k, list, bad = 0, {}, {}
  body[#body + 1] = L.text(8, y + 16, tostring(n) .. ':')
  for m = 2, n - 1 do if gcd(m, n) == 1 then
    local X, Y = 46 + 32 * (k % 8), y + 30 * (k // 8); k = k + 1
    if not prime(m) then bad[#bad + 1] = m; body[#body + 1] = ('<rect x="%d" y="%d" width="28" height="24" style="fill:var(--ink);fill-opacity:.28"/>'):format(X, Y) end
    body[#body + 1] = ('<g class="arrow"><path d="M%d %d h28 v24 h-28 Z"/></g>'):format(X, Y)
    body[#body + 1] = L.text(X + 14, Y + 17, tostring(m), 'middle')
    list[#list + 1] = tostring(m)
  end end
  said[#said + 1] = ('For %d: %s.'):format(n, table.concat(list, ', '))
  return k, bad
end
local a, none = rows(30, 8); local b, bad = rows(60, 56)
assert(a == 7 and #none == 0 and b == 15 and #bad == 1 and bad[1] == 49)
L.write('bonse-sixty', 310, 122, table.concat(said, ' ') .. ' Only 49 has a grey ground.', body,
  'The numbers between 1 and 30 that have no common factor with 30, and the same for 60. All are primes, except the grey one: 49 is 7 · 7.')
