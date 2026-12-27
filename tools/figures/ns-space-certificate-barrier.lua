-- The step "Below a barrier" of lean/explain/ns-space-certificate.md: the barrier of LeanBoard/Certificate/Example.lean for viscosity 1 and
-- three crossed waves of strength 1. With g = e^(-4 pi^2 t): G = 2 pi g, H = 4 pi^2 g, R = 4 pi^2 g^4, and
-- B = e^((2/pi + 2)(1 - g) + 2t) (1/25 + (3/4)(1 - g^4)). It must grow faster than (4G + 2H + 1) B + 3R and stay below 16 up to T = 1/10.
-- Run from the repository root: lua tools/figures/ns-space-certificate-barrier.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local pi, T, most = math.pi, 0.1, 16
local function left(t) return math.exp(-4 * pi ^ 2 * t) end
local function B(t) local g = left(t); return math.exp((2 / pi + 2) * (1 - g) + 2 * t) * (1 / 25 + 3 / 4 * (1 - g ^ 4)) end
local top = 0
for i = 1, 999 do
  local t = T * i / 1000; local g = left(t)
  local slope = (B(t + 1e-6) - B(t - 1e-6)) / 2e-6
  assert(slope > (4 * 2 * pi * g + 2 * 4 * pi ^ 2 * g + 1) * B(t) + 3 * 4 * pi ^ 2 * g ^ 4)
  top = math.max(top, B(t))
end
top = math.max(top, B(T))
assert(top < 12.9 and top > 12.6 and top < most)
local late = (1 + math.log(6 * pi ^ 2)) / (8 * pi ^ 2) -- the time of trouble_only_early_log for this start
assert(late < T)

local to = L.frame(0, T, 0, most, 34, 292, 24, 138)
local ox, oy = to(0, 0); local ex, ly = to(T, most); local lx = to(late, 0); local ty = select(2, to(T, B(T)))
local p, fill = {}, { { ox, oy } }
for i = 0, 100 do local x, y = to(T * i / 100, B(T * i / 100)); p[#p + 1] = { x, y }; fill[#fill + 1] = { x, y } end
fill[#fill + 1] = { ex, oy }
local body = {
  '<g class="arrow"><path d="M' .. L.n(ox) .. ' ' .. L.n(oy) .. ' H' .. L.n(ex + 10) .. ' M' .. L.n(ox) .. ' ' .. L.n(oy) .. ' V14"/></g>',
  '<g class="arrow dashed"><path d="M' .. L.n(ox) .. ' ' .. L.n(ly) .. ' H' .. L.n(ex) .. ' M' .. L.n(lx) .. ' ' .. L.n(oy) .. ' V' .. L.n(ly) .. '"/></g>',
  '<g class="arrow"><path d="' .. L.path(p) .. '"/></g>',
  '<g class="dot"><circle cx="' .. L.n(ex) .. '" cy="' .. L.n(ty) .. '" r="4"/></g>',
  L.text(ox - 6, ly + 4, '16', 'end'), L.text(ox - 6, oy + 4, '0', 'end'),
  L.text(ox + 8, ly - 6, 'the limit'), L.text(ex - 12, oy - 34, 'the distance', 'end'), L.text(ex - 12, oy - 20, 'is below the curve', 'end'),
  L.text(lx, oy + 15, '0.064', 'middle'), L.text(ex, oy + 15, 'T = 0.1', 'middle'),
}
L.write('ns-space-certificate-barrier', 320, 164,
  'A curve against time, from almost zero up to about 12.8 at the time 0.1. A dashed line at 16 is the limit. The curve stays below it. A dashed line at the time 0.064 marks the last moment at which this flow could break down.',
  body,
  'The barrier for three crossed waves of strength 1, with viscosity 1, computed from its formula. The distance between the exact flow and the approximate one stays below the curve. The curve stays below 16 up to a time after 0.064.')
