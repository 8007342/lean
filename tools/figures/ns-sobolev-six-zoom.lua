-- Zooming a real flow, u(x) = (1 - |x|^2)^2 inside the unit ball, to u(lambda x). For each lambda the integrals are
-- computed numerically in spherical shells, and the ratio  int |u|^q / (int |Du|^2)^(q/2)  is drawn for q = 4, 6, 8,
-- divided by its value at lambda = 1, on doubling scales. Only q = 6 stays level.
-- Run from the repository root: lua tools/figures/ns-sobolev-six-zoom.lua
local function F(v) return string.format('%.1f', v) end
local N = 4000
-- radial integral of g(r) over the ball of radius 1/lambda in R^3, by the midpoint rule
local function ball(g, rmax)
  local h, t = rmax / N, 0
  for i = 1, N do local r = (i - 0.5) * h; t = t + g(r) * 4 * math.pi * r * r end
  return t * h
end
local function ratio(q, lam)
  local u = function(r) local w = 1 - (lam * r) ^ 2; return w > 0 and w * w or 0 end
  local du = function(r) local w = 1 - (lam * r) ^ 2; return w > 0 and 4 * lam * (lam * r) * w or 0 end -- |grad u(lambda x)|
  local Iq = ball(function(r) return u(r) ^ q end, 1 / lam)
  local D = ball(function(r) return du(r) ^ 2 end, 1 / lam)
  return Iq / D ^ (q / 2)
end
local qs, lams = { 4, 6, 8 }, {}
for k = -2, 2, 0.25 do lams[#lams + 1] = 2 ^ k end
local X0, X1, Ymid, Yax, unit = 30, 270, 96, 172, 18 -- one doubling of the ratio is `unit` pixels up
local function px(k) return X0 + (X1 - X0) * (k + 2) / 4 end
local s = {}
s[#s + 1] = '<figure><svg viewBox="0 0 320 200" role="img" aria-label="Three curves against the zoom factor lambda, from one quarter to four on doubling steps. For q equal to 6 the ratio of the integral of u to the sixth to the cube of the integral of the squared gradient stays level. For q equal to 4 it halves with each doubling of lambda, and for q equal to 8 it doubles.">'
s[#s + 1] = string.format('<g class="arrow"><path d="M%s %s H%s"/></g><g class="arrow dashed"><path d="M%s 24 V%s"/></g>', F(X0), F(Yax), F(X1 + 6), F(px(0)), F(Yax))
local cls = { [4] = 'arrow dashed', [6] = 'arrow', [8] = 'arrow dashed' }
local ends = {}
for _, q in ipairs(qs) do
  local r1, d = ratio(q, 1), {}
  for i, lam in ipairs(lams) do
    local y = Ymid - unit * math.log(ratio(q, lam) / r1, 2)
    d[#d + 1] = (i == 1 and 'M' or 'L') .. F(px(math.log(lam, 2))) .. ' ' .. F(y)
    ends[q] = y
  end
  -- the slope must be q/2 - 3 doublings per doubling of lambda
  local slope = math.log(ratio(q, 2) / r1, 2)
  assert(math.abs(slope - (q / 2 - 3)) < 1e-3, 'scaling of q = ' .. q .. ' is off: ' .. slope)
  s[#s + 1] = string.format('<g class="%s"><path d="%s"/></g>', cls[q], table.concat(d, ' '))
end
local function lab(x, y, t, anchor) s[#s + 1] = string.format('<text x="%s" y="%s" text-anchor="%s">%s</text>', F(x), F(y), anchor or 'middle', t) end
for _, q in ipairs(qs) do lab(X1 + 4, ends[q] + 4, 'q = ' .. q, 'start') end
for k = -2, 2 do lab(px(k), Yax + 16, ({ '1/4', '1/2', '1', '2', '4' })[k + 3]) end
lab(X1 + 6, Yax - 6, 'λ', 'end')
s[#s + 1] = '</svg>'
s[#s + 1] = '<figcaption>The ratio of the two sides for u(λx), where u = (1 − |x|²)² in the unit ball, computed for each λ and compared with λ = 1 (doubling scales). Only with the exponent 6 does zooming leave it unchanged.</figcaption></figure>'
local out = assert(io.open('lean/figures/ns-sobolev-six-zoom.html', 'w'))
out:write(table.concat(s, '\n'), '\n'); out:close()
