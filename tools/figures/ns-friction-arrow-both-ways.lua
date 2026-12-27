-- The step "Less at the end, and less at the start" of lean/explain/ns-friction-arrow.md: how much is stirred, in a film and in the same film run
-- backwards. The flow is exact: v = (sin(2 pi y) e^(-4 pi^2 nu t), 0), the slowest one to fade. The length T of the film is chosen so
-- that 8 pi^2 nu T = 1. Run from the repository root: lua tools/figures/ns-friction-arrow-both-ways.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local pi, nu = math.pi, 0.05
local T = 1 / (8 * pi ^ 2 * nu)
local function v(y, t) return math.sin(2 * pi * y) * math.exp(-4 * pi ^ 2 * nu * t) end
-- it obeys v_t = nu v_yy (the pressure is 0, and the flow does not carry itself)
for i = 1, 9 do
  local y, t, h = i / 10 + 0.03, T * i / 10, 1e-4
  local a, b = (v(y, t + h) - v(y, t - h)) / (2 * h), nu * (v(y + h, t) - 2 * v(y, t) + v(y - h, t)) / h ^ 2
  assert(math.abs(a - b) < 1e-4)
end
local function stir(t) return L.simpson(function(y) return v(y, t) ^ 2 end, 0, 1, 400) end
local s0, e = stir(0), math.exp(-1)
assert(math.abs(s0 - 0.5) < 1e-9 and math.abs(stir(T) / s0 - e) < 1e-9)
-- what the theorem on rest allows: at most e^(-8 pi^2 nu t) times the start
local function allowed(start, t) return start * math.exp(-8 * pi ^ 2 * nu * t) end
for i = 0, 40 do
  local t = T * i / 40
  assert(stir(t) <= allowed(stir(0), t) + 1e-9)                      -- the film keeps the rule
  if i > 0 then assert(stir(T - t) > allowed(stir(T), t) + 1e-3) end -- run backwards, it breaks it at once
end
assert(math.abs(stir(0) / allowed(stir(T), T) - math.exp(2)) < 1e-6) -- at the end by the factor e^2

local body = {}
local function curve(at, f, cls)
  local p = {}
  for i = 0, 60 do p[#p + 1] = { at(i / 60, f(T * i / 60)) } end
  body[#body + 1] = '<g class="' .. cls .. '"><path d="' .. L.path(p) .. '"/></g>'
end
local function panel(X, name)
  local at = L.frame(0, 1, 0, 1, X, X + 130, 34, 154)
  body[#body + 1] = '<g class="arrow"><path d="M' .. L.n(X) .. ' 26 V154 H' .. L.n(X + 138) .. '"/></g>'
  body[#body + 1] = L.text(X, 16, name)
  body[#body + 1] = L.text(X, 170, 'start') .. L.text(X + 130, 170, 'end', 'end')
  return at
end
local a = panel(16, 'the film')
curve(a, function(t) return stir(t) / s0 end, 'arrow')
local b = panel(182, 'run backwards')
curve(b, function(t) return stir(T - t) / s0 end, 'arrow')
curve(b, function(t) return allowed(stir(T), t) / s0 end, 'arrow dashed')
body[#body + 1] = L.text(276, 146, 'allowed', 'middle')
L.write('ns-friction-arrow-both-ways', 330, 178,
  'Two graphs of how much is stirred. In the film the curve falls from the start to the end. In the film run backwards the curve rises, while a dashed curve below it falls: that is the most that friction allows.',
  body,
  'How much is stirred, computed for an exact flow of sliding layers. In the film it falls. Run backwards it rises, but friction allows at most the dashed curve. So the film run backwards does not obey the equations.')
