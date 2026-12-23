-- mertens-third-error: for the primes p <= 23, the error r_p = log(1 - 1/p) + 1/p (dots, all negative) against
-- the bound 2/p^2 of the proof (the shaded band from -2/p^2 to 2/p^2). Run from the repository root.
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local P = N.frame { x0 = 0, x1 = 24, y0 = -0.55, y1 = 0.55, L = 40 }
local up, dn = {}, {}
for x = 2, 24, 0.25 do up[#up + 1] = { x, 2 / x ^ 2 }; dn[#dn + 1] = { x, -2 / x ^ 2 } end
local band = {}
for _, p in ipairs(up) do band[#band + 1] = p end
for i = #dn, 1, -1 do band[#band + 1] = dn[i] end
P:add('<path class="s1" d="' .. P:d(band) .. ' Z"/>')
P:axes({ { 2, '2' }, { 5, '5' }, { 11, '11' }, { 17, '17' }, { 23, 'p = 23' } }, { { -0.5, '−0.5' }, { 0, '0' }, { 0.5, '0.5' } }, 0)
local dots, sum = {}, 0
for _, p in ipairs(N.primes(23)) do
  local r = math.log(1 - 1 / p) + 1 / p
  dots[#dots + 1] = string.format('<circle cx="%s" cy="%s" r="4"/>', N.f(P.X(p)), N.f(P.Y(r)))
end
P:add('<g class="dot">' .. table.concat(dots) .. '</g>')
P:text(7, 0.36, '±2/p²', 'start')
P:text(3.2, -0.42, string.format('r₂ = −%.3f', -(math.log(0.5) + 0.5)), 'start')
local S = 0
for _, p in ipairs(N.primes(1000000)) do S = S + math.log(1 - 1 / p) + 1 / p end
N.write('mertens-third-error', P:svg(string.format('Dots for the primes from 2 to 23 at the height of log of 1 minus 1 over p, plus 1 over p. All are negative, the first is %.3f, and they shrink fast toward zero, always inside a shaded band between minus and plus 2 over p squared.', math.log(0.5) + 0.5)),
  string.format('The error r_p for the first primes, inside the band ±2/p² of the proof. The band has a finite total, so the errors add up to a number S; computed over the primes below a million, S ≈ %.4f.', S))
