-- The cut-off of the Liouville proof, built from exp(-1/t): phi_R(r) = 1 for r <= R, 0 for r >= 2R, smooth between.
-- Drawn for R = 1 and R = 2 together with the largest slope of each, computed numerically: doubling R halves it,
-- so |grad phi|^2 <= L / R^2 with one L for every R.
-- Run from the repository root: lua tools/figures/liouville-space-cutoff.lua
local function F(v) return string.format('%.1f', v) end
local function psi(t) return t > 0 and math.exp(-1 / t) or 0 end
local function step(t) return psi(t) / (psi(t) + psi(1 - t)) end -- 0 for t <= 0, 1 for t >= 1, smooth
local function phi(R, r) return 1 - step(r / R - 1) end
local function maxslope(R)
  local m, h = 0, 1e-4
  for i = 0, 40000 do local r = 4.5 * i / 40000; m = math.max(m, math.abs(phi(R, r + h) - phi(R, r - h)) / (2 * h)) end
  return m
end
local m1, m2 = maxslope(1), maxslope(2)
assert(math.abs(m1 / m2 - 2) < 1e-3, 'doubling R must halve the slope')
local X0, X1, Y0, Y1, rmax = 30, 300, 150, 40, 4.5
local function px(r) return X0 + (X1 - X0) * r / rmax end
local function py(v) return Y0 - (Y0 - Y1) * v end
local s = {}
s[#s + 1] = '<figure><svg viewBox="0 0 320 190" role="img" aria-label="Two smooth cut-off curves against the distance r from the centre. The first equals 1 up to r equal to 1 and falls smoothly to 0 at r equal to 2. The second equals 1 up to 2 and falls to 0 at 4, half as steeply.">'
s[#s + 1] = string.format('<rect class="s1" x="%s" y="%s" width="%s" height="%s"/>', F(px(1)), F(Y1), F(px(2) - px(1)), F(Y0 - Y1))
s[#s + 1] = string.format('<rect class="s2" x="%s" y="%s" width="%s" height="%s"/>', F(px(2)), F(Y1), F(px(4) - px(2)), F(Y0 - Y1))
s[#s + 1] = string.format('<g class="arrow"><path d="M%s %s H%s"/><path d="M%s %s V%s"/></g>', F(X0), F(Y0), F(X1 + 6), F(X0), F(Y0), F(Y1 - 14))
for _, R in ipairs({ 1, 2 }) do
  local d = {}
  for i = 0, 300 do local r = rmax * i / 300; d[#d + 1] = (i == 0 and 'M' or 'L') .. F(px(r)) .. ' ' .. F(py(phi(R, r))) end
  s[#s + 1] = string.format('<g class="%s"><path d="%s"/></g>', R == 1 and 'arrow' or 'arrow dashed', table.concat(d, ' '))
end
local function lab(x, y, t, anchor) s[#s + 1] = string.format('<text x="%s" y="%s" text-anchor="%s">%s</text>', F(x), F(y), anchor or 'middle', t) end
for r = 1, 4 do lab(px(r), Y0 + 16, tostring(r)) end
lab(X0, Y0 + 16, '0'); lab(X1 + 6, Y0 - 6, 'r', 'end'); lab(X0 - 6, py(1) + 4, '1', 'end')
lab(px(1.5), Y1 - 8, string.format('R = 1: slope ≤ %.2f', m1))
lab(px(3), Y1 - 22, string.format('R = 2: slope ≤ %.2f', m2))
s[#s + 1] = '</svg>'
s[#s + 1] = string.format('<figcaption>The cut-off for R = 1 (solid) and R = 2 (dashed), made from e<sup>−1/t</sup>. Twice the radius gives half the largest slope (%.2f and %.2f), so its square is at most L/R².</figcaption></figure>', m1, m2)
local out = assert(io.open('lean/figures/liouville-space-cutoff.html', 'w'))
out:write(table.concat(s, '\n'), '\n'); out:close()
