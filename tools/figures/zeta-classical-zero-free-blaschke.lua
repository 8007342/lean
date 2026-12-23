-- zeta-classical-zero-free-blaschke: the disc of radius R round c, the smaller disc of radius r, and a zero rho to the
-- left of c. The term 1/(c - rho) - conj(c - rho)/R^2 that division by the zero takes out of f'/f has real part
-- Re(c - rho) (1/|c - rho|^2 - 1/R^2), which is >= 0 on the whole left half; the script checks this on a grid.
-- Run from the repository root: lua tools/figures/zeta-classical-zero-free-blaschke.lua
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local C = N.C
local R, r = 1, 0.6
local function term(rho) -- with c = 0
  local d = C.sub({ 0, 0 }, rho)
  return C.sub(C.div({ 1, 0 }, d), C.scale({ d[1], -d[2] }, 1 / R ^ 2))
end
local minre = math.huge
for i = -100, 0 do
  for j = -100, 100 do
    local z = { i / 100 * R, j / 100 * R }
    if (i < 0) and C.abs(z) <= R then minre = math.min(minre, term(z)[1]) end
  end
end
assert(minre >= 0, 'the term has negative real part somewhere on the left half')
local P = N.frame { W = 320, H = 220, L = 10, R = 110, T = 10, Bm = 10, x0 = -1.1, x1 = 1.1, y0 = -1.1, y1 = 1.1 }
local s = (P.X(1) - P.X(0))
local half = {}
for k = 0, 48 do local a = math.pi / 2 + math.pi * k / 48; half[#half + 1] = { R * math.cos(a), R * math.sin(a) } end
P:add('<path class="s1" d="' .. P:d(half) .. ' Z"/>')
local circ, small = {}, {}
for k = 0, 96 do
  local a = 2 * math.pi * k / 96
  circ[#circ + 1] = { R * math.cos(a), R * math.sin(a) }
  small[#small + 1] = { r * math.cos(a), r * math.sin(a) }
end
P:curve(circ)
P:curve(small, 'arrow dashed')
P:curve({ { 0, -R }, { 0, R } }, 'arrow dashed')
local rho = { -0.45, 0.3 }
local tr = term(rho)
P:add(string.format('<g class="dot"><circle cx="%s" cy="%s" r="4"/><circle cx="%s" cy="%s" r="4"/></g>', N.f(P.X(0)), N.f(P.Y(0)), N.f(P.X(rho[1])), N.f(P.Y(rho[2]))))
P:text(0.06, -0.12, 'c', 'start')
P:text(rho[1], rho[2] + 0.1, 'ρ', 'middle')
local tx = P.W - P.R + 8
P:text(tx, 40, 'R = 1, r = 0.6', 'start', true)
P:text(tx, 80, 'for this ρ:', 'start', true)
P:text(tx, 100, string.format('Re term = %.2f', tr[1]), 'start', true)
P:text(tx, 140, 'shaded: zeros', 'start', true)
P:text(tx, 160, 'left of c, where', 'start', true)
P:text(tx, 180, 'Re term ≥ 0', 'start', true)
N.write('zeta-classical-zero-free-blaschke', P:svg(string.format('A circle of radius R equal to 1 round the centre c, a dashed circle of radius 0.6 inside it, and the left half of the disc shaded. A zero rho lies in the shaded half. For this rho the real part of the term taken out of f prime over f is %.2f, and on the whole shaded half it is at least 0.', tr[1])),
  string.format('Dividing by a zero ρ in the shaded half takes a term with non-negative real part out of f′/f at the centre; for the ρ drawn it is %.2f. The dashed circle is the smaller disc of radius r.', tr[1]))
