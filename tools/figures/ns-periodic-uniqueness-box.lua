-- The step "Work over one box" of lean/explain/ns-periodic-uniqueness.md, in one dimension.
-- f(x) = 0.6 sin 2 pi x + 0.35 cos(4 pi x + 1) + 0.2 sin(6 pi x + 0.5) repeats with period 1. Over any box B of length 1
-- it has the same value at both ends, so the integral of f' over B is 0: the area above the axis equals the area below.
-- Run from the repository root: lua tools/figures/ns-periodic-uniqueness-box.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local tau = 2 * math.pi
local function f(x) return 0.6 * math.sin(tau * x) + 0.35 * math.cos(2 * tau * x + 1) + 0.2 * math.sin(3 * tau * x + 0.5) end
local function df(x) return 0.6 * tau * math.cos(tau * x) - 0.7 * tau * math.sin(2 * tau * x + 1) + 0.6 * tau * math.cos(3 * tau * x + 0.5) end
-- df is the derivative of f
for _, x in ipairs({ 0.13, 0.5, 1.77 }) do assert(math.abs((f(x + 1e-6) - f(x - 1e-6)) / 2e-6 - df(x)) < 1e-6) end
local a, b = 0.8, 1.8 -- the box B
local pos = L.simpson(function(x) return math.max(df(x), 0) end, a, b, 20000)
local neg = L.simpson(function(x) return math.min(df(x), 0) end, a, b, 20000)
assert(math.abs(pos + neg) < 1e-6 and math.abs(f(b) - f(a)) < 1e-12)

local top = L.frame(0, 2.6, -1.2, 1.2, 30, 300, 12, 82)
local bot = L.frame(0, 2.6, -12, 12, 30, 300, 104, 178)
local body = {}
local Xa, Ya = top(a, 1.2)
local Xb = top(b, 0)
local _, Yb = bot(0, -12)
body[#body + 1] = string.format('<rect class="s3" x="%s" y="%s" width="%s" height="%s"/>', L.n(Xa), L.n(Ya), L.n(Xb - Xa), L.n(Yb - Ya))
-- the areas of f' over B, above and below the axis
local function area(sign)
  local pts = { { bot(a, 0) } }
  for i = 0, 400 do local x = a + (b - a) * i / 400; local v = df(x); pts[#pts + 1] = { bot(x, sign * v > 0 and v or 0) } end
  pts[#pts + 1] = { bot(b, 0) }
  return L.path(pts, true)
end
body[#body + 1] = '<path class="s1" d="' .. area(1) .. '"/><path class="s2" d="' .. area(-1) .. '"/>'
local fp, dp = {}, {}
for i = 0, 520 do
  local x = 2.6 * i / 520
  fp[#fp + 1] = { top(x, f(x)) }
  dp[#dp + 1] = { bot(x, df(x)) }
end
local x0, y0 = top(0, 0)
local x1 = top(2.6, 0)
local _, z0 = bot(0, 0)
body[#body + 1] = '<g class="arrow"><path d="' .. L.path(fp) .. '"/><path d="' .. L.path(dp) .. '"/><path d="M'
  .. L.n(x0) .. ' ' .. L.n(z0) .. ' H' .. L.n(x1) .. '"/></g>'
local pa = { top(a, f(a)) }
local pb = { top(b, f(b)) }
body[#body + 1] = '<g class="arrow dashed"><path d="' .. L.path({ { pa[1] - 20, pa[2] }, { pb[1] + 20, pb[2] } }) .. '"/></g>'
body[#body + 1] = '<g class="dot"><circle cx="' .. L.n(pa[1]) .. '" cy="' .. L.n(pa[2]) .. '" r="4"/><circle cx="' .. L.n(pb[1]) .. '" cy="' .. L.n(pb[2]) .. '" r="4"/></g>'
body[#body + 1] = L.text(18, 52, 'f', 'middle') .. L.text(18, 146, 'f′', 'middle')
body[#body + 1] = L.text((Xa + Xb) / 2, 196, 'one box B: areas ' .. L.n(pos, 2) .. ' and −' .. L.n(-neg, 2), 'middle')

L.write('ns-periodic-uniqueness-box', 320, 204,
  'Above, a function f that repeats with period 1, drawn over more than two periods. A shaded band marks one box B of length 1; ' ..
  'f has the same value at its two ends, joined by a dashed line. Below, the derivative of f, with the area above the axis inside B, ' ..
  L.n(pos, 2) .. ', equal to the area below, so its integral over B is 0.',
  body,
  'A repeating f takes the same value at both ends of a box, so ∫ f′ over the box is 0. The same holds for each derivative of a repeating field, in each direction.')
