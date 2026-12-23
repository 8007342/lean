-- Shared helpers for the figures of the prime-number and zeta pages (mertens-*, polya-vinogradov, zeta-*):
-- primes, complex numbers, the Riemann zeta function by Euler-Maclaurin, and a small SVG plot.
-- Each figure script in tools/figures/ requires this file and writes one lean/figures/<name>.html.
local M = {}

-- Primes up to n, by the sieve of Eratosthenes.
function M.primes(n)
  local comp, ps = {}, {}
  for i = 2, n do
    if not comp[i] then
      ps[#ps + 1] = i
      for j = i * i, n, i do comp[j] = true end
    end
  end
  return ps
end

-- von Mangoldt: a table L with L[d] = log p if d is a power of the prime p, and nil otherwise.
function M.mangoldt(n)
  local L = {}
  for _, p in ipairs(M.primes(n)) do
    local q = p
    while q <= n do L[q] = math.log(p); q = q * p end
  end
  return L
end

-- Complex numbers as {re, im}.
local C = {}
M.C = C
function C.new(a, b) return { a, b or 0 } end
function C.add(x, y) return { x[1] + y[1], x[2] + y[2] } end
function C.sub(x, y) return { x[1] - y[1], x[2] - y[2] } end
function C.mul(x, y) return { x[1] * y[1] - x[2] * y[2], x[1] * y[2] + x[2] * y[1] } end
function C.scale(x, r) return { x[1] * r, x[2] * r } end
function C.div(x, y)
  local d = y[1] * y[1] + y[2] * y[2]
  return { (x[1] * y[1] + x[2] * y[2]) / d, (x[2] * y[1] - x[1] * y[2]) / d }
end
function C.abs(x) return math.sqrt(x[1] * x[1] + x[2] * x[2]) end
function C.expi(t) return { math.cos(t), math.sin(t) } end
-- n^(-s) for a real n > 0.
function C.npow(n, s)
  local l = math.log(n)
  local r = math.exp(-s[1] * l)
  return { r * math.cos(-s[2] * l), r * math.sin(-s[2] * l) }
end

-- Riemann zeta for s ~= 1 with Re s > -10, by Euler-Maclaurin summation with N terms and 12 Bernoulli corrections.
-- The error is far below the width of a line for |Im s| <= 150.
local B = { 1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6, -3617 / 510, 43867 / 798, -174611 / 330,
  854513 / 138, -236364091 / 2730 }
function M.zeta(s)
  local N = 40 + math.floor(math.abs(s[2]))
  local sum = { 0, 0 }
  for n = 1, N - 1 do sum = C.add(sum, C.npow(n, s)) end
  local Ns = C.npow(N, s) -- N^(-s)
  sum = C.add(sum, C.div(C.scale(Ns, N), C.sub(s, { 1, 0 }))) -- N^(1-s)/(s-1)
  sum = C.add(sum, C.scale(Ns, 0.5))
  local rising = s -- s(s+1)...(s+2k-2)
  local fact = 2   -- (2k)!
  local Np = C.scale(Ns, 1 / N) -- N^(-s-1)
  for k = 1, #B do
    sum = C.add(sum, C.scale(C.mul(rising, Np), B[k] / fact))
    rising = C.mul(rising, C.mul(C.add(s, { 2 * k - 1, 0 }), C.add(s, { 2 * k, 0 })))
    fact = fact * (2 * k + 1) * (2 * k + 2)
    Np = C.scale(Np, 1 / (N * N))
  end
  return sum
end

-- zeta'/zeta at s, by a central difference (zeta is analytic away from 1).
function M.logderiv(s)
  local h = 1e-5
  local d = C.scale(C.sub(M.zeta({ s[1] + h, s[2] }), M.zeta({ s[1] - h, s[2] })), 1 / (2 * h))
  return C.div(d, M.zeta(s))
end

-- Hardy's Z(t) = e^(i theta(t)) zeta(1/2 + it), real for real t; theta by its Stirling series.
function M.hardyZ(t)
  local th = t / 2 * math.log(t / (2 * math.pi)) - t / 2 - math.pi / 8 + 1 / (48 * t) + 7 / (5760 * t ^ 3)
  return C.mul(C.expi(th), M.zeta({ 0.5, t }))[1]
end

-- Ordinates of the zeros of zeta on the critical line in (a, b): sign changes of Z, refined by bisection.
function M.zeros(a, b)
  local out, step = {}, 0.02
  local t, z = a, M.hardyZ(a)
  while t < b do
    local u = math.min(t + step, b)
    local w = M.hardyZ(u)
    if z * w < 0 then
      local lo, hi, zl = t, u, z
      for _ = 1, 40 do
        local m = (lo + hi) / 2
        local zm = M.hardyZ(m)
        if zl * zm <= 0 then hi = m else lo, zl = m, zm end
      end
      out[#out + 1] = (lo + hi) / 2
    end
    t, z = u, w
  end
  return out
end

-- Numbers in SVG: at most one decimal.
function M.f(x)
  local s = string.format('%.1f', x)
  s = s:gsub('%.0$', '')
  if s == '-0' then s = '0' end
  return s
end

-- A plot frame: data box [x0,x1] x [y0,y1] drawn into the pixel box (L, T, R, Bm) of a W x H viewBox.
function M.frame(o)
  local P = { W = o.W or 320, H = o.H or 180, L = o.L or 34, T = o.T or 14, R = o.R or 10, Bm = o.Bm or 26,
    x0 = o.x0, x1 = o.x1, y0 = o.y0, y1 = o.y1, xlog = o.xlog, out = {} }
  local function fx(x)
    if P.xlog then x = math.log(x); return P.L + (x - math.log(P.x0)) / (math.log(P.x1) - math.log(P.x0)) * (P.W - P.L - P.R) end
    return P.L + (x - P.x0) / (P.x1 - P.x0) * (P.W - P.L - P.R)
  end
  local function fy(y) return P.H - P.Bm - (y - P.y0) / (P.y1 - P.y0) * (P.H - P.T - P.Bm) end
  P.X, P.Y = fx, fy
  function P:add(s) self.out[#self.out + 1] = s end
  -- A polyline through points {x, y}, as the d of a path.
  function P:d(pts)
    local b = {}
    for i, p in ipairs(pts) do b[#b + 1] = (i == 1 and 'M' or 'L') .. M.f(fx(p[1])) .. ' ' .. M.f(fy(p[2])) end
    return table.concat(b, ' ')
  end
  function P:curve(pts, cls) self:add(string.format('<g class="%s"><path d="%s"/></g>', cls or 'arrow', self:d(pts))) end
  function P:hline(y, cls) self:curve({ { self.x0, y }, { self.x1, y } }, cls or 'arrow dashed') end
  function P:vline(x, cls) self:curve({ { x, self.y0 }, { x, self.y1 } }, cls or 'arrow dashed') end
  function P:text(x, y, s, anchor, px)
    local X, Y = px and x or fx(x), px and y or fy(y)
    self:add(string.format('<text x="%s" y="%s"%s>%s</text>', M.f(X), M.f(Y), anchor and (' text-anchor="' .. anchor .. '"') or '', s))
  end
  -- Axes: the x axis at y = y0 (or at ay), the y axis at x = x0, ticks with labels.
  function P:axes(xt, yt, ay)
    local ya = ay or self.y0
    local b = { 'M' .. M.f(fx(self.x0)) .. ' ' .. M.f(fy(ya)) .. ' L' .. M.f(fx(self.x1)) .. ' ' .. M.f(fy(ya)),
      'M' .. M.f(fx(self.x0)) .. ' ' .. M.f(fy(self.y0)) .. ' L' .. M.f(fx(self.x0)) .. ' ' .. M.f(fy(self.y1)) }
    for _, t in ipairs(xt or {}) do b[#b + 1] = 'M' .. M.f(fx(t[1])) .. ' ' .. M.f(fy(ya) - 3) .. ' V' .. M.f(fy(ya) + 3) end
    for _, t in ipairs(yt or {}) do b[#b + 1] = 'M' .. M.f(fx(self.x0) - 3) .. ' ' .. M.f(fy(t[1])) .. ' H' .. M.f(fx(self.x0) + 3) end
    self:add('<g class="arrow"><path d="' .. table.concat(b, ' ') .. '"/></g>')
    for _, t in ipairs(xt or {}) do
      local X = fx(t[1])
      self:text(X, fy(self.y0) + 17, t[2], X > self.W - self.R - 24 and 'end' or 'middle', true)
    end
    for _, t in ipairs(yt or {}) do self:text(fx(self.x0) - 6, fy(t[1]) + 4, t[2], 'end', true) end
  end
  function P:svg(label)
    return string.format('<svg viewBox="0 0 %d %d" role="img" aria-label="%s">\n%s</svg>', self.W, self.H, label, table.concat(self.out, '\n'))
  end
  return P
end

-- Write lean/figures/<name>.html (run from the repository root).
function M.write(name, svg, caption)
  assert(not caption:find('<'), 'a caption is plain text')
  local s = '<figure>' .. svg .. '\n<figcaption>' .. caption .. '</figcaption></figure>\n'
  local fh = assert(io.open('lean/figures/' .. name .. '.html', 'w'))
  fh:write(s)
  fh:close()
  io.write('wrote lean/figures/', name, '.html\n')
end

-- Make `require 'numplot'` work from the repository root.
return M
