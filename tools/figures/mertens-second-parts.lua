-- mertens-second-parts: A(t) = sum over p <= t of log p / p, a staircase, beside log t, for 2 <= t <= 300.
-- Run from the repository root: lua tools/figures/mertens-second-parts.lua
package.path = 'tools/figures/lib/?.lua;' .. package.path
local N = require 'numplot'
local top = 300
local P = N.frame { x0 = 0, x1 = top, y0 = 0, y1 = 6, L = 24 }
local stair, A, lo, hi = { { 2, 0 } }, 0, math.huge, -math.huge
local isp = {}
for _, p in ipairs(N.primes(top)) do isp[p] = true end
for n = 2, top do
  if isp[n] then
    stair[#stair + 1] = { n, A }
    A = A + math.log(n) / n
    stair[#stair + 1] = { n, A }
  end
  local r = A - math.log(n)
  lo, hi = math.min(lo, r), math.max(hi, r)
end
stair[#stair + 1] = { top, A }
-- The band between the staircase and log t.
local band = {}
for _, p in ipairs(stair) do band[#band + 1] = p end
for t = top, 2, -2 do band[#band + 1] = { t, math.log(t) } end
P:add('<path class="s2" d="' .. P:d(band) .. ' Z"/>')
local lg = {}
for t = 2, top, 2 do lg[#lg + 1] = { t, math.log(t) } end
P:axes({ { 2, '2' }, { 100, '100' }, { 200, '200' }, { 300, 't = 300' } }, { { 0, '0' }, { 2, '2' }, { 4, '4' }, { 6, '6' } })
P:curve(lg, 'arrow dashed')
P:curve(stair)
P:text(150, 5.6, 'log t (dashed)', 'middle')
P:text(200, 2.6, 'A(t), a staircase', 'middle')
N.write('mertens-second-parts', P:svg(string.format('A graph for t from 2 to 300. A rising staircase, the sum of log p over p for primes up to t, stays below the dashed curve log t. The shaded gap between them, R of t, stays between minus %.1f and minus %.1f.', -lo, -hi)),
  (string.format('A(t) jumps by log p / p at each prime p and runs beside log t. For t up to 300 their difference R(t) lies between %.1f and %.1f; the first theorem bounds it for all t.', lo, hi):gsub('%-', '−')))
