-- mertens-first-powers: for each exponent k = 2..6, the sum over primes of log p / p^k (bars), against the bound
-- (1/2^(k-2)) * sum over n >= 2 of log n / n^2 used in the proof (dots). Run from the repository root.
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local ps = N.primes(200000)
-- sum over n >= 2 of log n / n^2: direct to 10^6, then the integral of log t / t^2 from 10^6 on, (log x + 1)/x.
local S, X = 0, 1000000
for n = 2, X do S = S + math.log(n) / (n * n) end
S = S + (math.log(X) + 1) / X
local P = N.frame { x0 = 1.4, x1 = 6.6, y0 = 0, y1 = 1, L = 34, Bm = 30 }
local dots = {}
for k = 2, 6 do
  local a = 0
  for _, p in ipairs(ps) do a = a + math.log(p) / p ^ k end
  local x, w = P.X(k - 0.28), P.X(k + 0.28) - P.X(k - 0.28)
  P:add(string.format('<rect class="s2" x="%s" y="%s" width="%s" height="%s"/>', N.f(x), N.f(P.Y(a)), N.f(w), N.f(P.Y(0) - P.Y(a))))
  dots[#dots + 1] = string.format('<circle cx="%s" cy="%s" r="4"/>', N.f(P.X(k)), N.f(P.Y(S / 2 ^ (k - 2))))
end
P:axes({ { 2, 'p²' }, { 3, 'p³' }, { 4, 'p⁴' }, { 5, 'p⁵' }, { 6, 'p⁶' } }, { { 0, '0' }, { 0.5, '0.5' }, { 1, '1' } })
P:add('<g class="dot">' .. table.concat(dots) .. '</g>')
P:text(2.35, S + 0.02, string.format('bound %.2f', S), 'start')
P:text(4.4, 0.5, 'bars: the true sums', 'middle')
P:text(4.4, 0.38, 'dots: the bounds, halving', 'middle')
N.write('mertens-first-powers', P:svg(string.format('A bar chart over the exponents 2 to 6. Each bar is the sum over all primes of log p over p to that power: about %.2f for squares and falling fast. Above each bar a dot marks the bound of the proof, %.2f for squares and half as much at each next exponent.', (function() local a = 0 for _, p in ipairs(ps) do a = a + math.log(p) / p ^ 2 end return a end)(), S)),
  'What the higher prime powers add to the sum, exponent by exponent, computed over the primes below 200000. Each stays under its dot, and the dots add up to twice the first one.')
