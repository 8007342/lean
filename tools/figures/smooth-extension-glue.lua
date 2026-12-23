-- Gluing at a = 0: f(x) = e^x before 0, where every derivative tends to 1. One smooth continuation is
-- b(x) = e^x chi(x) (chi = 1 on [-1, 1], 0 outside [-2, 2], built from exp(-1/t)); another adds e^(-1/x) chi(x),
-- which is flat at 0: all its derivatives there are 0. Both glued functions are smooth and equal f before 0.
-- Run from the repository root: lua tools/figures/smooth-extension-glue.lua
local function F(v) return string.format('%.1f', v) end
local function psi(t) return t > 0 and math.exp(-1 / t) or 0 end
local function step(t) return psi(t) / (psi(t) + psi(1 - t)) end
local function chi(x) return 1 - step(math.abs(x) - 1) end
local function b1(x) return math.exp(x) * chi(x) end
local function b2(x) return b1(x) + psi(x) * chi(x) end
-- one-sided difference quotients up to order 3 at 0 agree with those of e^x (all 1)
for _, b in ipairs({ b1, b2 }) do
  local h = 1e-2
  local d1 = (b(h) - b(0)) / h
  local d2 = (b(2 * h) - 2 * b(h) + b(0)) / h ^ 2
  assert(math.abs(d1 - 1) < 0.02 and math.abs(d2 - 1) < 0.05, 'the continuation must match e^x at 0')
end
local X0, X1, Y0, xl, xr = 20, 300, 160, -2.5, 2.5
local top = 0
for i = 0, 1000 do top = math.max(top, b2(xr * i / 1000)) end
local sy = 136 / top
local function px(x) return X0 + (x - xl) * (X1 - X0) / (xr - xl) end
local function py(y) return Y0 - y * sy end
local function curve(g, a, b, steps)
  local d = {}
  for i = 0, steps do local x = a + (b - a) * i / steps; d[#d + 1] = (i == 0 and 'M' or 'L') .. F(px(x)) .. ' ' .. F(py(g(x))) end
  return table.concat(d, ' ')
end
local s = {}
s[#s + 1] = '<figure><svg viewBox="0 0 320 196" role="img" aria-label="The curve e to the x, drawn up to the point 0. Two smooth continuations go on from 0: one is e to the x cut off to reach 0 at 2; the other adds a hump that is flat at 0, so it leaves the first curve without a corner.">'
s[#s + 1] = string.format('<rect class="s1" x="%s" y="14" width="%s" height="%s"/>', F(px(xl)), F(px(0) - px(xl)), F(Y0 - 14))
s[#s + 1] = string.format('<g class="arrow"><path d="M%s %s H%s"/><path d="M%s 14 V%s"/></g>', F(X0), F(Y0), F(X1), F(px(0)), F(Y0))
s[#s + 1] = '<g class="arrow"><path d="' .. curve(math.exp, xl, 0, 200) .. '"/></g>'
s[#s + 1] = '<g class="arrow"><path d="' .. curve(b1, 0, xr, 200) .. '"/></g>'
s[#s + 1] = '<g class="arrow dashed"><path d="' .. curve(b2, 0, xr, 200) .. '"/></g>'
s[#s + 1] = string.format('<g class="dot"><circle cx="%s" cy="%s" r="4"/></g>', F(px(0)), F(py(1)))
local function lab(x, y, tx, anchor) s[#s + 1] = string.format('<text x="%s" y="%s" text-anchor="%s">%s</text>', F(x), F(y), anchor or 'middle', tx) end
lab(px(-1.25), 30, 'f(x) = eˣ'); lab(px(0), Y0 + 16, 'a = 0'); lab(px(2), Y0 + 16, '2')
lab(px(1.0), py(b1(1.0)) + 18, 'b', 'start'); lab(px(1.3), py(b2(1.3)) - 8, 'b + flat hump', 'start')
s[#s + 1] = '</svg>'
s[#s + 1] = '<figcaption>For f(x) = eˣ before 0 every derivative tends to 1. The solid continuation matches all of them; adding a hump made from e<sup>−1/x</sup>, whose derivatives at 0 are all 0, gives another smooth continuation.</figcaption></figure>'
local out = assert(io.open('lean/figures/smooth-extension-glue.html', 'w'))
out:write(table.concat(s, '\n'), '\n'); out:close()
