-- The step "Forty primes in a row" of lean/explain/prime-polynomial.md: n² + n + 41 for n = 0 to 49. Primes are full squares, the others are empty.
-- Run from the repository root: lua tools/figures/prime-polynomial-forty.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local function divisor(m) local d = 2; while d * d <= m do if m % d == 0 then return d end; d = d + 1 end; return m end
local body, bad = {}, {}
for n = 0, 49 do
  local v, X, Y = n * n + n + 41, 48 + 25 * (n % 10), 24 + 23 * (n // 10)
  if divisor(v) == v then body[#body + 1] = ('<rect x="%d" y="%d" width="18" height="17" style="fill:var(--ink);fill-opacity:.75"/>'):format(X, Y)
  else bad[#bad + 1] = n; body[#body + 1] = ('<rect x="%d" y="%d" width="18" height="17" style="fill:none;stroke:var(--ink)"/>'):format(X, Y) end
end
for c = 0, 9 do body[#body + 1] = L.text(57 + 25 * c, 16, tostring(c), 'middle') end
for r = 0, 4 do body[#body + 1] = L.text(38, 37 + 23 * r, tostring(10 * r), 'end') end
assert(table.concat(bad, ' ') == '40 41 44 49')
L.write('prime-polynomial-forty', 306, 142, 'Five rows of ten squares, for n = 0 to 49. The first forty are full. Empty are only those for n = 40, 41, 44 and 49.', body,
  'Euler’s n² + n + 41 for n = 0 to 49. Add the number on the left and the number at the top to get n. A full square is a prime. The first gap is at n = 40, where the value is 41 · 41.')
