-- polya-vinogradov-bound: for q = 13 and a = 1..12, the exact bound 1/sin(pi a/q) for the inner sum (bars) and the
-- simpler bound q/2 (1/a + 1/(q - a)) of the proof (dots). Run from the repository root.
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local q = 13
local P = N.frame { x0 = 0.3, x1 = q - 0.3, y0 = 0, y1 = 7.5, L = 24 }
local dots, sumb, sumd = {}, 0, 0
for a = 1, q - 1 do
  local b = 1 / math.sin(math.pi * a / q)
  local d = q / 2 * (1 / a + 1 / (q - a))
  sumb, sumd = sumb + b, sumd + d
  P:add(string.format('<rect class="s2" x="%s" y="%s" width="%s" height="%s"/>', N.f(P.X(a - 0.32)), N.f(P.Y(b)), N.f(P.X(a + 0.32) - P.X(a - 0.32)), N.f(P.Y(0) - P.Y(b))))
  dots[#dots + 1] = string.format('<circle cx="%s" cy="%s" r="4"/>', N.f(P.X(a)), N.f(P.Y(d)))
end
P:axes({ { 1, 'a = 1' }, { 4, '4' }, { 7, '7' }, { 9, '9' }, { 12, '12' } }, { { 0, '0' }, { 2, '2' }, { 4, '4' }, { 6, '6' } })
P:add('<g class="dot">' .. table.concat(dots) .. '</g>')
P:text(q / 2, 6.6, 'dots: q/2 (1/a + 1/(q−a))', 'middle')
P:text(q / 2, 5.5, 'bars: 1/sin(πa/q)', 'middle')
local cap = q * (1 + math.log(q))
N.write('polya-vinogradov-bound', P:svg(string.format('A bar chart for q equal to 13 and a from 1 to 12. The bars, 1 over the sine of pi a over q, are tall at both ends and low in the middle. A dot above each bar marks q over 2 times 1 over a plus 1 over q minus a, always at least as high. The dots add up to %.1f, below q times 1 plus log q, which is %.1f.', sumd, cap)),
  string.format('For q = 13: for each a, the first bound 1/sin(πa/q) for the inner sum (bars) and the simpler bound used in the proof (dots). The dots add up to %.1f, within q(1 + log q) ≈ %.1f.', sumd, cap))
