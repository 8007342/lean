-- The relay: x, the rule, f(x), the machine for B, the answer. For lean/explain/np-complete-fast.md.
-- The numbers are the limits of the machine that the proof builds (compInPolyTime in lean/LeanBoard/PNP/Composition.lean):
-- p(n) + (2m + 2) + q(m), with m = n + c p(n).
-- Run from the repository root: lua tools/figures/np-complete-fast-relay.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L, F = require('ns_lib'), require('np_complete_fast_lib')
local box, line, mid = F.box, F.line, F.mid
local function comma(v) local s = tostring(v); local n; repeat s, n = s:gsub('^(%d+)(%d%d%d)', '%1 %2') until n == 0; return s end

local function limits(n) -- p(n) = n^2, c = 1, q(m) = m^2
  local p = n * n; local m = n + p
  return p, m, 2 * m + 2, m * m, p + (2 * m + 2) + m * m
end
local p, m, carry, q, all = limits(10)
assert(p == 100 and m == 110 and carry == 222 and q == 12100 and all == 12422)
local function seconds(n) local _, _, _, _, t = limits(n); return t / 1e9 end -- a billion steps in a second
assert(math.abs(seconds(1000) / 60 - 17) < 0.5 and math.abs(seconds(10000) / 86400 - 116) < 0.5)
L.write('np-complete-fast-relay', 320, 268,
  ('From top to bottom. A question x of A with 10 bits. The rule turns it into a question of B in at most %d steps, and it has at most %d bits. To carry it over takes at most %d steps. The machine for B answers in at most %d steps. The answer is also the answer for x. Together at most %d steps.'):format(p, m, carry, q, all),
  { box(20, 8, 150, 34), mid(95, 30, 'x: 10 bits'), L.text(182, 30, 'a question of A'),
    line(95, 44, 95, 82), L.text(108, 68, ('the rule: at most %d steps'):format(p)),
    box(20, 84, 150, 34), mid(95, 106, ('f(x): at most %d bits'):format(m)), L.text(182, 106, 'a question of B'),
    line(95, 120, 95, 172, true), L.text(108, 142, ('carry it over: at most %d'):format(carry)), L.text(108, 162, ('machine for B: at most %s'):format(comma(q))),
    box(20, 174, 150, 34), mid(95, 196, 'yes or no'), L.text(182, 196, 'the same for x'),
    mid(160, 244, ('together at most %s steps'):format(comma(all))) },
  'One question of A, answered with a machine for B. The limits are an example: n² steps for the rule, and m² steps for B. The second arrow is dashed, because nobody knows a fast machine for an NP-complete B.')
