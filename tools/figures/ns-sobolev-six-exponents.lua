-- The exponents of Sobolev's inequality in dimension 3: the line 1/q = 1/p - 1/3, and the point p = 2, q = 6 on it.
-- Run from the repository root: lua tools/figures/ns-sobolev-six-exponents.lua
local n = 3
local function F(v) return string.format('%.1f', v) end
local X0, X1, Y0, Y1 = 50, 300, 170, 20 -- plot box: 1/p from 0 to 1 across, 1/q from 0 to 1 up
local function px(a) return X0 + (X1 - X0) * a end
local function py(b) return Y0 - (Y0 - Y1) * b end
local p, q = 2, nil
q = 1 / (1 / p - 1 / n)
assert(math.abs(q - 6) < 1e-12, 'p = 2 must give q = 6')
-- the line runs from 1/p = 1/n (where 1/q = 0) to 1/p = 1 (p = 1, where q = n/(n-1))
local a0, a1 = 1 / n, 1
local s = {}
s[#s + 1] = '<figure><svg viewBox="0 0 320 200" role="img" aria-label="Axes for 1 over p across and 1 over q up, each from 0 to 1. The allowed exponents lie on the straight line 1 over q equals 1 over p minus 1 third, which starts at 1 over p equal to 1 third and rises with slope 1. The point 1 over p equal to one half, 1 over q equal to one sixth is marked: p is 2 and q is 6.">'
s[#s + 1] = string.format('<g class="arrow"><path d="M%s %s H%s"/><path d="M%s %s V%s"/></g>', F(X0), F(Y0), F(X1 + 8), F(X0), F(Y0), F(Y1 - 8))
s[#s + 1] = string.format('<g class="arrow"><path d="M%s %s L%s %s"/></g>', F(px(a0)), F(py(0)), F(px(a1)), F(py(a1 - 1 / n)))
s[#s + 1] = string.format('<g class="arrow dashed"><path d="M%s %s V%s H%s"/></g>', F(px(1 / p)), F(Y0), F(py(1 / q)), F(X0))
s[#s + 1] = string.format('<g class="dot"><circle cx="%s" cy="%s" r="5"/></g>', F(px(1 / p)), F(py(1 / q)))
local function lab(x, y, t, anchor) s[#s + 1] = string.format('<text x="%s" y="%s" text-anchor="%s">%s</text>', F(x), F(y), anchor or 'middle', t) end
lab(px(0), Y0 + 16, '0'); lab(px(1 / n), Y0 + 16, '1/3'); lab(px(1 / p), Y0 + 16, '1/2'); lab(px(1), Y0 + 16, '1')
lab(X0 - 6, py(1 / q) + 4, '1/6', 'end'); lab(X0 - 6, py(1) + 4, '1', 'end'); lab(X0 - 6, py(2 / 3) + 4, '2/3', 'end')
lab(X1 + 8, Y0 - 6, '1/p', 'end'); lab(X0 + 6, Y1 - 6, '1/q', 'start')
lab(px(1 / p) - 8, py(1 / q) - 10, 'p = 2, q = 6', 'end')
lab(px(0.78), py(0.78 - 1 / n) - 14, '1/q = 1/p − 1/3', 'end')
s[#s + 1] = '</svg>'
s[#s + 1] = '<figcaption>In space, Mathlib’s inequality holds on this line of exponents. Measuring the derivative with p = 2 lands on 1/q = 1/6, so q = 6.</figcaption></figure>'
local out = assert(io.open('lean/figures/ns-sobolev-six-exponents.html', 'w'))
out:write(table.concat(s, '\n'), '\n'); out:close()
