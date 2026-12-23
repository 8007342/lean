-- Real right triangles with whole sides: the primitive ones (from m > n > 0, coprime, of opposite parity: legs
-- m^2 - n^2 and 2mn, hypotenuse m^2 + n^2), the six with the smallest areas, each drawn in its true shape, with its
-- area between two consecutive squares. The script also checks every primitive triangle with hypotenuse below
-- 10 000: none has a square area. (A multiple k times a triangle has area k^2 times as large, so that is enough.)
-- Run from the repository root: lua tools/figures/fermat-right-triangle-areas.lua
local function F(v) return string.format('%.1f', v) end
local function gcd(a, b) while b ~= 0 do a, b = b, a % b end; return a end
local function isqrt(n) local r = math.floor(math.sqrt(n)); while r * r > n do r = r - 1 end; while (r + 1) * (r + 1) <= n do r = r + 1 end; return r end
local LIMIT = 10000
local tris, checked = {}, 0
for m = 2, 100 do for n = 1, m - 1 do
  if (m - n) % 2 == 1 and gcd(m, n) == 1 and m * m + n * n < LIMIT then
    local a, b, c = m * m - n * n, 2 * m * n, m * m + n * n
    local A = a * b // 2
    local r = isqrt(A)
    assert(r * r ~= A, 'a square area: ' .. a .. ', ' .. b .. ', ' .. c)
    checked = checked + 1
    tris[#tris + 1] = { a = math.min(a, b), b = math.max(a, b), c = c, A = A, r = r }
  end
end end
table.sort(tris, function(p, q) if p.A ~= q.A then return p.A < q.A end; return p.c < q.c end)
local s = {}
local said = {}
for i = 1, 6 do local t = tris[i]; said[i] = string.format('%d, %d, %d with area %d', t.a, t.b, t.c, t.A) end
s[#s + 1] = '<figure><svg viewBox="0 0 320 236" role="img" aria-label="Six right triangles with whole sides, each drawn in its own shape and scaled to fit the same box: ' .. table.concat(said, '; ') .. '. Each area lies strictly between two consecutive squares.">'
local W, Hh = 70, 60 -- each triangle fits a box W by Hh
for i = 1, 6 do
  local t = tris[i]
  local col, row = (i - 1) % 3, (i - 1) // 3
  local ox, oy = 18 + col * 102, 16 + row * 112
  local k = math.min(W / t.b, Hh / t.a) -- one scale per triangle: the shape is true, the size is not
  local x0, y0 = ox, oy + Hh
  local d = string.format('M%s %s L%s %s L%s %s Z', F(x0), F(y0), F(x0 + t.b * k), F(y0), F(x0), F(y0 - t.a * k))
  s[#s + 1] = string.format('<path class="s%d" d="%s"/><g class="arrow"><path d="%s"/></g>', (i - 1) % 3 + 1, d, d)
  s[#s + 1] = string.format('<text x="%s" y="%s" text-anchor="start">%d, %d, %d</text>', F(ox), F(oy + Hh + 16), t.a, t.b, t.c)
  s[#s + 1] = string.format('<text x="%s" y="%s" text-anchor="start">%d² &lt; %d &lt; %d²</text>', F(ox), F(oy + Hh + 32), t.r, t.A, t.r + 1)
end
s[#s + 1] = '</svg>'
s[#s + 1] = string.format('<figcaption>The six right triangles with whole sides and no common factor that have the smallest areas, each in its true shape but not to scale, with its area between two squares. The script that draws them checks all %d such triangles with hypotenuse below %d: none has a square area.</figcaption></figure>', checked, LIMIT)
local out = assert(io.open('lean/figures/fermat-right-triangle-areas.html', 'w'))
out:write(table.concat(s, '\n'), '\n'); out:close()
