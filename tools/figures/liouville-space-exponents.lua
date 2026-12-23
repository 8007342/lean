-- The exponents in the Liouville proof: a bounded f has int_{B_R} f^2 <= C R^n. Each partial derivative lowers the
-- exponent by 2 (Growth.pd). Below n a harmonic function with that growth is constant zero, and below 0 it is zero at
-- once. Drawn for n = 2, 3 and 6: the chain n, n-2, n-4, ... until it is negative.
-- Run from the repository root: lua tools/figures/liouville-space-exponents.lua
local function F(v) return string.format('%.1f', v) end
local amin, amax, X0, X1 = -2, 6, 30, 300
local function px(a) return X0 + (X1 - X0) * (a - amin) / (amax - amin) end
local dims = { 2, 3, 6 }
local s = {}
s[#s + 1] = '<figure><svg viewBox="0 0 320 196" role="img" aria-label="Three rows, for dimensions 2, 3 and 6, on an axis of growth exponents from minus 2 to 6. Each row starts at the exponent n of the bounded function f and steps down by 2 with each derivative until the exponent is negative: 2, 0, minus 2; then 3, 1, minus 1; then 6, 4, 2, 0, minus 2.">'
s[#s + 1] = string.format('<rect class="s3" x="%s" y="16" width="%s" height="142"/>', F(px(amin)), F(px(0) - px(amin)))
local ytop = 36
for i, n in ipairs(dims) do
  local y = ytop + (i - 1) * 44
  s[#s + 1] = string.format('<rect class="s1" x="%s" y="%s" width="%s" height="18"/>', F(px(0)), F(y - 9), F(px(n) - px(0)))
  local chain, a = {}, n
  repeat chain[#chain + 1] = a; a = a - 2 until chain[#chain] < 0
  local d = {}
  for k = 1, #chain - 1 do d[#d + 1] = string.format('M%s %s L%s %s', F(px(chain[k]) - 6), F(y), F(px(chain[k + 1]) + 7), F(y)) end
  s[#s + 1] = string.format('<g class="arrow"><path d="%s"/></g>', table.concat(d, ' '))
  local c = {}
  for k = 1, #chain do c[#c + 1] = string.format('<circle cx="%s" cy="%s" r="5"/>', F(px(chain[k])), F(y)) end
  s[#s + 1] = '<g class="dot">' .. table.concat(c) .. '</g>'
  s[#s + 1] = string.format('<text x="%s" y="%s" text-anchor="middle">n = %d</text>', F(px(n)), F(y - 12), n)
end
s[#s + 1] = string.format('<g class="arrow"><path d="M%s 166 H%s"/></g>', F(X0), F(X1))
for a = amin, amax, 2 do s[#s + 1] = string.format('<text x="%s" y="182" text-anchor="middle">%s</text>', F(px(a)), a < 0 and ('−' .. -a) or tostring(a)) end
s[#s + 1] = string.format('<text x="%s" y="194" text-anchor="middle">below 0: zero</text>', F(px(-1)))
s[#s + 1] = '</svg>'
s[#s + 1] = '<figcaption>The exponent a in ∫ g² ≤ C Rᵃ over the ball B<sub>R</sub>, for f and its derivatives. Each derivative moves it 2 to the left. Once a is negative (the band on the left) the function is zero, and the steps back show that all first derivatives of f are zero.</figcaption></figure>'
local out = assert(io.open('lean/figures/liouville-space-exponents.html', 'w'))
out:write(table.concat(s, '\n'), '\n'); out:close()
