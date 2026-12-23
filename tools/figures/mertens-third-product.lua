-- mertens-third-product: log x times the product over p <= x of (1 - 1/p), for 2 <= x <= 10^6 on a logarithmic
-- axis, and the line at e^(-gamma), its limit by a theorem beyond this proof. Run from the repository root.
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local top = 1000000
local ps = N.primes(top)
local gamma = 0.57721566490153286
local P = N.frame { x0 = 2, x1 = top, y0 = 0, y1 = 0.9, xlog = true, L = 34 }
local pts, prod, nextx = {}, 1, 2
for i, p in ipairs(ps) do
  local q = ps[i + 1] or top
  -- just before the next prime, the product is constant and log x has grown
  if p >= nextx or p < 50 then pts[#pts + 1] = { p, math.log(p) * prod * (1 - 1 / p) }; nextx = p * 1.03 end
  prod = prod * (1 - 1 / p)
  if q - 1 > p and (p < 50) then pts[#pts + 1] = { q - 1e-9, math.log(q - 1e-9) * prod } end
end
-- The dashed line is e^(-gamma), the value of c that a further theorem gives (not this proof).
local c = math.exp(-gamma)
P:axes({ { 2, '2' }, { 100, '100' }, { 10000, '10⁴' }, { top, 'x = 10⁶' } }, { { 0, '0' }, { c, string.format('%.2f', c) } })
P:hline(c)
P:curve(pts)
P:text(math.sqrt(2 * top), c + 0.12, string.format('e^(−γ) = %.4f', c), 'middle')
N.write('mertens-third-product', P:svg(string.format('A graph of log x times the product of 1 minus 1 over p over the primes up to x, for x from 2 to a million on a logarithmic scale. It rises at first and then settles onto a dashed line at e to the minus gamma, about %.4f.', c)),
  string.format('The product times log x, computed for x up to a million (logarithmic axis). This proof shows that it has a positive limit c; the dashed line is e^(−γ) ≈ %.4f, the value a further theorem gives.', c))
