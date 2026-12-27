-- The step "At most two points for each pair" of lean/explain/anning-erdos.md: the triangle A = (0, 0), B = (3, 0), C = (0, 4), and for each
-- pair of whole numbers (k, m) the number of points P of the plane with PA - PB = k and PA - PC = m.
-- With r = PA: 6x = 9 - k^2 + 2kr and 8y = 16 - m^2 + 2mr, and x^2 + y^2 = r^2 is a quadratic equation for r with whole coefficients.
-- Run from the repository root: lua tools/figures/anning-erdos-pairs.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local function near(a, b) return math.abs(a - b) < 1e-9 end
local function points(k, m)
  local p, q, s, t = 4 * (9 - k * k), 8 * k, 3 * (16 - m * m), 6 * m -- 24x = p + q r and 24y = s + t r
  local a, b, c = q * q + t * t - 576, 2 * (p * q + s * t), p * p + s * s
  assert(not (a == 0 and b == 0 and c == 0), 'the equation must say something')
  local roots = {}
  if a == 0 then if b ~= 0 then roots[1] = -c / b end
  else
    local d = b * b - 4 * a * c
    if d == 0 then roots[1] = -b / (2 * a)
    elseif d > 0 then roots[1], roots[2] = (-b - math.sqrt(d)) / (2 * a), (-b + math.sqrt(d)) / (2 * a) end
  end
  local n = 0
  for _, r in ipairs(roots) do
    -- r, r - k and r - m are distances, so none is below 0; the equations squared have lost that
    if r > -1e-9 and r - k > -1e-9 and r - m > -1e-9 then
      local x, y = (p + q * r) / 24, (s + t * r) / 24
      local function dist(u, v) return math.sqrt((x - u) ^ 2 + (y - v) ^ 2) end
      assert(near(dist(0, 0), r) and near(dist(3, 0), r - k) and near(dist(0, 4), r - m))
      n = n + 1
    end
  end
  return n
end
local total, count, body = 0, { [0] = 0, 0, 0 }, {}
local X, Y = function(k) return 172 + 34 * k end, function(m) return 146 - 25 * m end
for m = -4, 4 do for k = -3, 3 do
  local n = points(k, m)
  total, count[n] = total + n, count[n] + 1
  body[#body + 1] = ('<rect style="fill:none;stroke:var(--line)" x="%d" y="%d" width="34" height="25"/>'):format(X(k) - 17, Y(m) - 12)
  for i = 1, n do body[#body + 1] = ('<circle cx="%s" cy="%d" r="5" style="fill:var(--ink)"/>'):format(L.n(X(k) + (n == 2 and (2 * i - 3) * 7 or 0)), Y(m)) end
end end
for k = -3, 3 do body[#body + 1] = L.text(X(k), 278, (tostring(k):gsub('-', '−')), 'middle') end
for m = -4, 4 do body[#body + 1] = L.text(44, Y(m) + 5, (tostring(m):gsub('-', '−')), 'end') end
body[#body + 1] = L.text(172, 298, 'k = PA − PB', 'middle')
body[#body + 1] = L.text(8, 20, 'm = PA − PC')
assert(count[0] + count[1] + count[2] == 63)
print(total, count[0], count[1], count[2])
L.write('anning-erdos-pairs', 330, 306,
  ('A table with 7 columns for k and 9 rows for m. Each of its 63 boxes has no dot, one dot or two dots: %d boxes have none, %d have one and %d have two.'):format(count[0], count[1], count[2]),
  body,
  ('The triangle with the sides 3, 4 and 5: A at the right angle, B at the distance 3, C at the distance 4. Each box is a pair of whole differences, and each dot is a point P of the plane with these differences. The script finds %d points. The theorem allows 2 for each box, so 126.'):format(total))
