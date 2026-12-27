-- The step "The echo" of lean/explain/prime-polynomial.md: n² + 1 from n = 1 on, where the value is v = 2, in steps of v² = 4. Each value is
-- v (1 + v s), as in many_prime_factors. Run from the repository root: lua tools/figures/prime-polynomial-steps.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local body, said, v = {}, {}, 2
local function X(n) return 32 + 20.5 * (n - 1) end
body[#body + 1] = ('<g class="arrow"><path d="M%s 74 H312"/></g>'):format(L.n(X(1) - 14))
for n = 1, 14 do body[#body + 1] = ('<path d="M%s 71 V77" style="stroke:var(--ink)"/>'):format(L.n(X(n))) end
for i = 0, 3 do
  local n = 1 + v * v * i; local w = n * n + 1; local u = w // v
  assert(w == v * u and u % v == 1)
  body[#body + 1] = ('<circle cx="%s" cy="74" r="5" style="fill:var(--ink)"/>'):format(L.n(X(n)))
  body[#body + 1] = L.text(X(n), 96, 'n = ' .. n, 'middle')
  body[#body + 1] = L.text(X(n), 122, tostring(w), 'middle'); body[#body + 1] = L.text(X(n), 142, ('= %d · %d'):format(v, u), 'middle')
  if i < 3 then local a, b = X(n), X(n + 4)
    body[#body + 1] = ('<g class="arrow"><path d="M%s 64 Q%s 14 %s 64"/><path d="%s"/></g>'):format(L.n(a + 2), L.n((a + b) / 2), L.n(b - 3), L.head(b - 3, 64, b - a, 100, 6))
    body[#body + 1] = L.text((a + b) / 2, 30, '+ 4', 'middle') end
  said[#said + 1] = ('At n = %d the value is %d, that is %d times %d.'):format(n, w, v, u)
end
L.write('prime-polynomial-steps', 320, 152, 'A line of numbers with jumps of 4, from 1 to 5, to 9, to 13. ' .. table.concat(said, ' '), body,
  'The polynomial n² + 1. At n = 1 its value is 2. In steps of 2 · 2 = 4 the factor 2 comes back each time. The other factor is odd: divided by 2, it leaves 1.')
