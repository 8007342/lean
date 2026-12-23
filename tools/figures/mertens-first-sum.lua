-- mertens-first-sum: the sum of Lambda(d)/d over d <= N minus log N, for N = 2..3000, inside the band of the proved
-- bound log 4 + 4. Run from the repository root: lua tools/figures/mertens-first-sum.lua
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local top = 3000
local L = N.mangoldt(top)
local K = math.log(4) + 4
local P = N.frame { x0 = 0, x1 = top, y0 = -6, y1 = 6, L = 30 }
P:add(string.format('<rect class="s1" x="%s" y="%s" width="%s" height="%s"/>', N.f(P.X(0)), N.f(P.Y(K)), N.f(P.X(top) - P.X(0)), N.f(P.Y(-K) - P.Y(K))))
local pts, s = {}, 0
for n = 1, top do
  if L[n] then s = s + L[n] / n end
  if n >= 2 and (n % 10 == 0 or n < 50) then pts[#pts + 1] = { n, s - math.log(n) } end
end
P:axes({ { 0, '0' }, { 1000, '1000' }, { 2000, '2000' }, { 3000, 'N = 3000' } }, { { -K, '−5.4' }, { 0, '0' }, { K, '5.4' } }, 0)
P:curve(pts)
P:text(1500, K - 1.3, 'the proved band ±(log 4 + 4)', 'middle')
P:text(1500, -2.2, 'the true difference', 'middle')
N.write('mertens-first-sum', P:svg('A graph for N from 2 to 3000 of the sum of Lambda of d over d, for d up to N, minus log N. The curve settles near minus 0.58 and stays well inside a shaded band from minus 5.4 to plus 5.4, the bound log 4 plus 4 that the proof gives.'),
  'The sum of Λ(d)/d over d ≤ N, minus log N, computed for N up to 3000. The proof only needs it to stay inside the shaded band; in fact it stays much closer to zero.')
