-- One term of Borel's series: t(x) = x^3 chi(Mx) / 3!, where chi = 1 on [-1, 1], 0 outside [-2, 2], smooth between
-- (built from exp(-1/t)). Near 0 it equals x^3/3!, so its third derivative at 0 is 1, whatever M is. Drawn for
-- M = 1, 2, 4 with x^3/3! dashed; the largest values of t, t' and t'' are computed and shrink as M grows.
-- Run from the repository root: lua tools/figures/smooth-extension-terms.lua
local function F(v) return string.format('%.1f', v) end
local function psi(t) return t > 0 and math.exp(-1 / t) or 0 end
local function step(t) return psi(t) / (psi(t) + psi(1 - t)) end
local function chi(x) return 1 - step(math.abs(x) - 1) end
local n = 3
local fact = 6
local function t(M, x) return x ^ n * chi(M * x) / fact end
local function sup(g) local m = 0; for i = -4400, 4400 do m = math.max(m, math.abs(g(i / 2000))) end; return m end
local function deriv(g, h) return function(x) return (g(x + h) - g(x - h)) / (2 * h) end end
local Ms, sups = { 1, 2, 4 }, {}
for _, M in ipairs(Ms) do
  local g = function(x) return t(M, x) end
  local g1 = deriv(g, 1e-4); local g2 = deriv(g1, 1e-4)
  sups[M] = { sup(g), sup(g1), sup(g2) }
  -- the third derivative at 0 is 1 for every M
  local h = 1e-2
  local d3 = (g(2 * h) - 2 * g(h) + 2 * g(-h) - g(-2 * h)) / (2 * h ^ 3)
  assert(math.abs(d3 - 1) < 1e-6, 'third derivative at 0')
end
for k = 1, 3 do assert(sups[4][k] < sups[2][k] and sups[2][k] < sups[1][k], 'the bounds must shrink') end
local X0, X1, Yc, sx, sy, xr = 20, 300, 96, 280 / 4.4, 150, 2.2
local function px(x) return X0 + (x + xr) * sx end
local function py(y) return Yc - y * sy end
local s = {}
s[#s + 1] = '<figure><svg viewBox="0 0 320 196" role="img" aria-label="The cubic x cubed over 6, dashed, and three cut-off copies of it for M equal to 1, 2 and 4. Each copy equals the cubic near 0 and is zero beyond 2 over M, so the larger M is, the smaller the copy.">'
s[#s + 1] = string.format('<g class="arrow"><path d="M%s %s H%s"/><path d="M%s 14 V178"/></g>', F(X0), F(Yc), F(X1), F(px(0)))
local d = {}
for i = 0, 440 do local x = -xr + i / 100; local y = x ^ 3 / fact
  if math.abs(y) <= 0.52 then d[#d + 1] = (#d == 0 and 'M' or 'L') .. F(px(x)) .. ' ' .. F(py(y)) end end
s[#s + 1] = '<g class="arrow dashed"><path d="' .. table.concat(d, ' ') .. '"/></g>'
for _, M in ipairs(Ms) do
  local e = {}
  for i = 0, 440 do local x = -xr + i / 100; e[#e + 1] = (i == 0 and 'M' or 'L') .. F(px(x)) .. ' ' .. F(py(t(M, x))) end
  s[#s + 1] = '<g class="arrow"><path d="' .. table.concat(e, ' ') .. '"/></g>'
end
local function lab(x, y, tx, anchor) s[#s + 1] = string.format('<text x="%s" y="%s" text-anchor="%s">%s</text>', F(x), F(y), anchor or 'middle', tx) end
-- label each copy at its peak on the right
for _, M in ipairs({ 1, 2 }) do
  local bx, by = 0, 0
  for i = 0, 2200 do local x = i / 1000; if t(M, x) > by then bx, by = x, t(M, x) end end
  lab(px(bx) + (M == 1 and 6 or -4), py(by) - 6, 'M = ' .. M, M == 1 and 'start' or 'end')
end
lab(px(1.32), py(0.5) + 4, 'x³/3!', 'end')
for _, x in ipairs({ -2, -1, 1, 2 }) do lab(px(x), Yc + 16, x < 0 and ('−' .. -x) or tostring(x)) end
s[#s + 1] = '</svg>'
s[#s + 1] = string.format('<figcaption>One term of the series for n = 3 and M = 1, 2, 4. Near 0 every copy is x³/3!, so its third derivative there is 1. Its largest value falls from %.3f to %.3f to %.4f, and its first two derivatives shrink too.</figcaption></figure>', sups[1][1], sups[2][1], sups[4][1])
local out = assert(io.open('lean/figures/smooth-extension-terms.html', 'w'))
out:write(table.concat(s, '\n'), '\n'); out:close()
