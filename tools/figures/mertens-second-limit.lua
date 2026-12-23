-- mertens-second-limit: g(x) = sum over p <= x of 1/p minus log log x, for 3 <= x <= 10^6 on a logarithmic axis,
-- and the constant M it tends to. M is computed as gamma + sum over p of (log(1 - 1/p) + 1/p) (Mertens), with
-- Euler's constant gamma as the one number put in by hand. Run from the repository root.
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local top = 1000000
local gamma = 0.57721566490153286
local ps = N.primes(top)
local Mc = gamma
for _, p in ipairs(ps) do Mc = Mc + math.log(1 - 1 / p) + 1 / p end
local P = N.frame { x0 = 3, x1 = top, y0 = 0, y1 = 0.9, xlog = true, L = 30 }
local pts, s, i = {}, 0, 1
local nextx = 3
for _, p in ipairs(ps) do
  while p > nextx do pts[#pts + 1] = { nextx, s - math.log(math.log(nextx)) }; nextx = nextx * 1.03 end
  s = s + 1 / p
  if p >= 3 then pts[#pts + 1] = { p, s - math.log(math.log(p)) } end
  if p > 1000 then break end
end
-- Beyond 1000 the jumps are tiny: sample.
for _, p in ipairs(ps) do
  if p > 1000 then
    s = s + 1 / p
    if p >= nextx then pts[#pts + 1] = { p, s - math.log(math.log(p)) }; nextx = nextx * 1.03 end
  end
end
P:axes({ { 3, '3' }, { 100, '100' }, { 10000, '10⁴' }, { top, 'x = 10⁶' } }, { { 0, '0' }, { Mc, string.format('%.2f', Mc) }, { 0.8, '0.8' } })
P:hline(Mc)
P:curve(pts)
P:text(math.sqrt(3 * top), Mc + 0.1, string.format('M = %.4f', Mc), 'middle')
N.write('mertens-second-limit', P:svg(string.format('A graph of the sum of 1 over p for primes up to x, minus log log x, for x from 3 to a million on a logarithmic scale. The curve jumps at small primes and then settles onto a dashed line at M, about %.4f.', Mc)),
  string.format('The difference g(x), computed for x up to a million (logarithmic axis). It settles down to M ≈ %.4f; this proof shows that the limit exists, and the value comes from Euler’s constant and a sum over primes.', Mc))
