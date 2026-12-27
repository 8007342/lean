-- The step "As many prime factors as you like" of lean/explain/prime-polynomial.md: n² + 1 at n = 1, at 1 + 2², and at 5 + 26². Each time all old
-- prime factors stay, and a new one comes. Run from the repository root: lua tools/figures/prime-polynomial-factors.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local function factors(m) local t, d = {}, 2; while d * d <= m do while m % d == 0 do t[#t + 1] = d; m = m // d end; d = d + 1 end; if m > 1 then t[#t + 1] = m end; return t end
local body, said, n, old = {}, {}, 1, {}
body[#body + 1] = L.text(8, 16, 'place'); body[#body + 1] = L.text(76, 16, 'value'); body[#body + 1] = L.text(154, 16, 'its prime factors')
for i = 1, 3 do
  local v, y = n * n + 1, 28 + 34 * (i - 1); local f, x = factors(v), 154
  assert(#f == i); for k, p in ipairs(old) do assert(f[k] == p) end
  body[#body + 1] = L.text(8, y + 17, 'n = ' .. n); body[#body + 1] = L.text(76, y + 17, tostring(v))
  for k, p in ipairs(f) do local w = 18 + 8 * #tostring(p)
    if k == #f then body[#body + 1] = ('<rect x="%d" y="%d" width="%d" height="24" style="fill:var(--ink);fill-opacity:.2"/>'):format(x, y, w) end
    body[#body + 1] = ('<g class="arrow"><path d="M%d %d h%d v24 h-%d Z"/></g>'):format(x, y, w, w); body[#body + 1] = L.text(x + w / 2, y + 17, tostring(p), 'middle'); x = x + w + 6 end
  said[#said + 1] = ('n = %d: %d, with the prime factors %s.'):format(n, v, table.concat(f, ', '))
  old, n = f, n + v * v
end
L.write('prime-polynomial-factors', 312, 130, table.concat(said, ' '), body,
  'The polynomial n² + 1 again. From each place one goes on by the square of the value: 1 + 4 = 5, and 5 + 26 · 26 = 681. The old prime factors stay. The one with the grey ground is new.')
