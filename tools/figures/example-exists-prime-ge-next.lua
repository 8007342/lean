-- The whole numbers from 0 to 30, primes marked, and for a few n the first prime at or above n, found by search.
-- Run from the repository root: lua tools/figures/example-exists-prime-ge-next.lua
local function F(v) return string.format('%.1f', v) end
local function prime(n) if n < 2 then return false end; for d = 2, math.floor(math.sqrt(n)) do if n % d == 0 then return false end end; return true end
local function next_prime(n) local p = n; while not prime(p) do p = p + 1 end; return p end
local top, X0, X1, Y = 30, 26, 306, 110
local function px(k) return X0 + (X1 - X0) * k / top end
local s = {}
local ns = { 0, 8, 14, 24 }
local said = {}
for _, n in ipairs(ns) do said[#said + 1] = string.format('from %d to %d', n, next_prime(n)) end
local ps = {}
for k = 0, top do if prime(k) then ps[#ps + 1] = tostring(k) end end
s[#s + 1] = '<figure><svg viewBox="0 0 320 150" role="img" aria-label="The numbers 0 to 30 on a line, with the primes ' .. table.concat(ps, ', ') .. ' marked. Arcs go from a number n to the first prime at or above it: ' .. table.concat(said, ', ') .. '.">'
s[#s + 1] = string.format('<g class="arrow"><path d="M%s %d H%s"/></g>', F(X0), Y, F(X1))
local ticks, dots = {}, {}
for k = 0, top do
  if prime(k) then dots[#dots + 1] = string.format('<circle cx="%s" cy="%d" r="4"/>', F(px(k)), Y)
  else ticks[#ticks + 1] = string.format('M%s %d V%d', F(px(k)), Y - 3, Y + 3) end
end
s[#s + 1] = '<g class="arrow"><path d="' .. table.concat(ticks, ' ') .. '"/></g>'
s[#s + 1] = '<g class="dot">' .. table.concat(dots) .. '</g>'
for k = 0, top do if prime(k) then s[#s + 1] = string.format('<text x="%s" y="%d" text-anchor="middle">%d</text>', F(px(k)), Y + 20, k) end end
for _, n in ipairs(ns) do
  local p = next_prime(n)
  local x1, x2 = px(n), px(p)
  local h = 14 + 6 * (p - n)
  s[#s + 1] = string.format('<path class="s%d" d="M%s %d Q%s %d %s %d Z"/>', (_ - 1) % 3 + 1, F(x1), Y, F((x1 + x2) / 2), Y - 2 * h, F(x2), Y)
  s[#s + 1] = string.format('<g class="arrow dashed"><path d="M%s %d Q%s %d %s %d"/></g>', F(x1), Y, F((x1 + x2) / 2), Y - 2 * h, F(x2), Y)
  s[#s + 1] = string.format('<text x="%s" y="%d" text-anchor="middle">n = %d</text>', F(x1), Y + 36, n)
end
s[#s + 1] = '</svg>'
s[#s + 1] = '<figcaption>The primes up to 30, and for a few n the first prime at or above n. The theorem says such a prime exists for every n, however far along the line.</figcaption></figure>'
local out = assert(io.open('lean/figures/example-exists-prime-ge-next.html', 'w'))
out:write(table.concat(s, '\n'), '\n'); out:close()
