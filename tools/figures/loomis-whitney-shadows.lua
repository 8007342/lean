-- A body made of unit cubes (heights H[x][y] over a 3 by 3 floor) and its three shadows, counted from the cubes:
-- on the floor (x, y), on the wall (x, z) and on the wall (y, z). Loomis-Whitney with f, g, h the indicators of
-- the shadows gives volume^2 <= product of the three areas; the script checks it.
-- Run from the repository root: lua tools/figures/loomis-whitney-shadows.lua
local function F(v) return string.format('%.1f', v) end
local H = { { 3, 2, 1 }, { 2, 1, 1 }, { 1, 1, 0 } } -- H[x+1][y+1]
local N = 3
local function filled(x, y, z) return x >= 0 and y >= 0 and z >= 0 and x < N and y < N and z < H[x + 1][y + 1] end
local V, Axy, Axz, Ayz = 0, 0, 0, 0
local xy, xz, yz = {}, {}, {}
for x = 0, N - 1 do for y = 0, N - 1 do for z = 0, N - 1 do
  if filled(x, y, z) then
    V = V + 1
    xy[x .. ',' .. y] = true; xz[x .. ',' .. z] = true; yz[y .. ',' .. z] = true
  end
end end end
for _ in pairs(xy) do Axy = Axy + 1 end
for _ in pairs(xz) do Axz = Axz + 1 end
for _ in pairs(yz) do Ayz = Ayz + 1 end
assert(V * V <= Axy * Axz * Ayz, 'Loomis-Whitney fails?')
local a, cx, cy = 17, 82, 58
local c30, s30 = math.sqrt(3) / 2, 0.5
local function P(x, y, z) return cx + (x - y) * a * c30, cy + (x + y) * a * s30 - z * a end
local function poly(pts)
  local d = {}
  for i, p in ipairs(pts) do local X, Y = P(p[1], p[2], p[3]); d[#d + 1] = (i == 1 and 'M' or 'L') .. F(X) .. ' ' .. F(Y) end
  return table.concat(d, ' ') .. ' Z'
end
local s = {}
s[#s + 1] = string.format('<figure><svg viewBox="0 0 320 210" role="img" aria-label="A staircase of %d unit cubes on a 3 by 3 floor, drawn in perspective, and its three shadows drawn flat beside it: %d squares on the floor, %d on one wall and %d on the other. The square of the volume, %d, is at most the product of the three areas, %d.">', V, Axy, Axz, Ayz, V * V, Axy * Axz * Ayz)
-- cubes from the back to the front; only faces with no cube against them
local cubes = {}
for x = 0, N - 1 do for y = 0, N - 1 do for z = 0, N - 1 do if filled(x, y, z) then cubes[#cubes + 1] = { x, y, z } end end end end
table.sort(cubes, function(p, q) return p[1] + p[2] + p[3] < q[1] + q[2] + q[3] end)
local edge = 'style="fill:var(--bg);stroke:var(--ink);stroke-width:.8"'
local function face(cls, pts) local d = poly(pts); s[#s + 1] = string.format('<path %s d="%s"/><path class="%s" d="%s"/>', edge, d, cls, d) end
for _, c in ipairs(cubes) do
  local x, y, z = c[1], c[2], c[3]
  if not filled(x, y, z + 1) then face('s1', { { x, y, z + 1 }, { x + 1, y, z + 1 }, { x + 1, y + 1, z + 1 }, { x, y + 1, z + 1 } }) end
  if not filled(x + 1, y, z) then face('s2', { { x + 1, y, z }, { x + 1, y + 1, z }, { x + 1, y + 1, z + 1 }, { x + 1, y, z + 1 } }) end
  if not filled(x, y + 1, z) then face('s3', { { x, y + 1, z }, { x + 1, y + 1, z }, { x + 1, y + 1, z + 1 }, { x, y + 1, z + 1 } }) end
end
-- the three shadows as flat grids
local g = 13
local function grid(ox, oy, set, cls, title, area)
  for u = 0, N - 1 do for v = 0, N - 1 do
    local on = set[u .. ',' .. v]
    s[#s + 1] = string.format('<rect %s x="%s" y="%s" width="%d" height="%d"/>', 'style="fill:none;stroke:var(--line)"', F(ox + u * g), F(oy - (v + 1) * g), g, g)
    if on then s[#s + 1] = string.format('<rect class="%s" x="%s" y="%s" width="%d" height="%d"/>', cls, F(ox + u * g), F(oy - (v + 1) * g), g, g) end
  end end
  s[#s + 1] = string.format('<text x="%s" y="%s" text-anchor="start">%s: %d</text>', F(ox + N * g + 8), F(oy - 14), title, area)
end
grid(190, 56, xy, 's1', 'floor', Axy)
grid(190, 112, xz, 's2', 'wall x, z', Axz)
grid(190, 168, yz, 's3', 'wall y, z', Ayz)
s[#s + 1] = string.format('<text x="160" y="200" text-anchor="middle">volume %d: %d² = %d ≤ %d · %d · %d = %d</text>', V, V, V * V, Axy, Axz, Ayz, Axy * Axz * Ayz)
s[#s + 1] = '</svg>'
s[#s + 1] = string.format('<figcaption>A body of %d cubes and its three shadows, counted square by square. The square of its volume is at most the product of the three areas. For a box the two sides are equal.</figcaption></figure>', V)
local out = assert(io.open('lean/figures/loomis-whitney-shadows.html', 'w'))
out:write(table.concat(s, '\n'), '\n'); out:close()
