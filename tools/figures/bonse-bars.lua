-- The step "The race" of lean/explain/bonse.md: the product of the first n primes and the square of the next prime, for n = 1 to 6.
-- The bars have lengths by the logarithm. Run from the repository root: lua tools/figures/bonse-bars.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local P = {}
do local m = 2; while #P < 7 do local ok = true; for _, p in ipairs(P) do if m % p == 0 then ok = false end end; if ok then P[#P + 1] = m end; m = m + 1 end end
local body, said, A = {}, {}, 1
local function X(v) return 46 + 48 * math.log(v, 10) end
for n = 1, 6 do
  A = A * P[n]; local q, y = P[n + 1] ^ 2 // 1 | 0, 26 + 40 * (n - 1)
  assert((q < A) == (n >= 4))
  body[#body + 1] = L.text(6, y + 20, 'n = ' .. n)
  body[#body + 1] = ('<rect x="46" y="%d" width="%s" height="13" style="fill:var(--ink);fill-opacity:.75"/>'):format(y, L.n(X(A) - 46))
  body[#body + 1] = ('<rect x="46" y="%d" width="%s" height="13" style="fill:none;stroke:var(--ink)"/>'):format(y + 16, L.n(X(q) - 46))
  body[#body + 1] = L.text(X(A) + 5, y + 11, tostring(A)); body[#body + 1] = L.text(X(q) + 5, y + 27, tostring(q))
  said[#said + 1] = ('n = %d: %d and %d.'):format(n, A, q)
end
body[#body + 1] = '<rect x="46" y="4" width="13" height="11" style="fill:var(--ink);fill-opacity:.75"/>'
body[#body + 1] = L.text(64, 14, 'product')
body[#body + 1] = '<rect x="132" y="4" width="13" height="11" style="fill:none;stroke:var(--ink)"/>'
body[#body + 1] = L.text(150, 14, 'square of the next prime')
L.write('bonse-bars', 318, 262, 'Two bars for each n from 1 to 6: the product of the first n primes, and the square of the next prime. ' .. table.concat(said, ' '), body,
  'The full bar is the product of the first n primes. The empty bar is the square of the next one. Up to n = 3 the square is larger. From n = 4 on it is smaller. The scale is logarithmic: equal steps mean equal factors.')
