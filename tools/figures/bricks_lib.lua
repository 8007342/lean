-- The pictures of lean/explain/bricks.md and the small picture lean/motifs/brick-strips.svg. Every filling is checked here cell by cell with
-- the rules of lean/LeanBoard/Defs/Bricks.lean. Each picture has a small script bricks-*.lua that names it.
-- A brick in a box is { p = first cell, s = lengths in each direction }. Cells are counted from 0.
local L = require('ns_lib')
return function(only)
local n = L.n
local function write(name, ...) if name == only then L.write(name, ...) end end
local function perms(k) if k == 1 then return { { 1 } } end; local t = {}; for _, p in ipairs(perms(k - 1)) do for i = 1, k do local q = { table.unpack(p) }; table.insert(q, i, k); t[#t + 1] = q end end; return t end
local function by(t) return table.concat(t, ' by ') end
local function product(t) local v = 1; for _, x in ipairs(t) do v = v * x end; return v end
local function divides(a, b) return b % a == 0 end
local function harmonic(a) for _, x in ipairs(a) do for _, y in ipairs(a) do if not divides(x, y) and not divides(y, x) then return false end end end; return true end
local function multiple(a, A) for _, s in ipairs(perms(#a)) do local ok = true; for i = 1, #a do ok = ok and divides(a[s[i]], A[i]) end; if ok then return true, s end end; return false end
local function turned(a, s) for _, p in ipairs(perms(#a)) do local ok = true; for i = 1, #a do ok = ok and a[p[i]] == s[i] end; if ok then return true end end; return false end
local function cells(b) local t = { {} }; for i = 1, #b.s do local u = {}; for _, x in ipairs(t) do for k = 0, b.s[i] - 1 do local y = { table.unpack(x) }; y[i] = b.p[i] + k; u[#u + 1] = y end end; t = u end; return t end
local function fills(a, A, T) local seen, k = {}, 0
  for _, b in ipairs(T) do if not turned(a, b.s) then return false end; for _, x in ipairs(cells(b)) do for i = 1, #A do if x[i] < 0 or x[i] >= A[i] then return false end end; local id = table.concat(x, ','); if seen[id] then return false end; seen[id] = true; k = k + 1 end end; return k == product(A) end
-- All bricks the same way, in straight rows
local function rows(s, A) local T = { { p = {}, s = s } }; for i = 1, #A do local u = {}; for _, b in ipairs(T) do for k = 0, A[i] - s[i], s[i] do local p = { table.unpack(b.p) }; p[i] = k; u[#u + 1] = { p = p, s = s } end end; T = u end; return T end
-- Can the brick a fill the box A in the plane? Tries every way: the first free cell must be covered by one of the two turns.
local function search(a, A) if product(A) % product(a) ~= 0 then return nil end; local on, T = {}, {}; for r = 0, A[1] - 1 do on[r] = {} end
  local function go() for r = 0, A[1] - 1 do for c = 0, A[2] - 1 do if not on[r][c] then
    for _, s in ipairs({ { a[1], a[2] }, { a[2], a[1] } }) do local ok = r + s[1] <= A[1] and c + s[2] <= A[2]; for i = 0, s[1] - 1 do for j = 0, s[2] - 1 do ok = ok and not on[r + i][c + j] end end
      if ok then local b = { p = { r, c }, s = s }; for _, x in ipairs(cells(b)) do on[x[1]][x[2]] = true end; T[#T + 1] = b; if go() then return true end; T[#T] = nil; for _, x in ipairs(cells(b)) do on[x[1]][x[2]] = false end end end
    return false end end end; return true end
  return go() and T or nil end

-- A corner view: the directions 1 and 2 go to the lower left and to the lower right, the direction 3 goes up.
local X, Y = math.cos(math.pi / 6), .5
local function view(x0, y0, u) return function(a, b, c) return x0 + (b - a) * X * u, y0 + (a + b) * Y * u - c * u end end
local function face(V, p, d, e, fill, thin) local function at(i, j) return V(p[1] + d[1] * i + e[1] * j, p[2] + d[2] * i + e[2] * j, p[3] + d[3] * i + e[3] * j) end
  local len = function(v) return math.max(v[1], v[2], v[3]) end; local a, b = len(d), len(e); local function pt(i, j) local x, y = at(i / a, j / b); return n(x) .. ' ' .. n(y) end
  local shape = 'M' .. pt(0, 0) .. 'L' .. pt(a, 0) .. 'L' .. pt(a, b) .. 'L' .. pt(0, b) .. 'Z'; local o = ('<path d="%s" style="fill:%s"/>'):format(shape, fill)
  if thin then local t = {}; for i = 1, a - 1 do t[#t + 1] = 'M' .. pt(i, 0) .. 'L' .. pt(i, b) end; for j = 1, b - 1 do t[#t + 1] = 'M' .. pt(0, j) .. 'L' .. pt(a, j) end; if #t > 0 then o = o .. '<path d="' .. table.concat(t) .. '" style="fill:none;stroke:var(--soft);stroke-width:.5"/>' end end
  return o .. ('<path d="%s" style="fill:none;stroke:var(--ink);stroke-width:1.3;stroke-linejoin:round"/>'):format(shape) end
local function mix(k, p) return ('color-mix(in srgb,var(--k%d) %d%%,var(--bg))'):format(k, p) end
local function solid(V, b, k, thin) local p, s = b.p, b.s
  return face(V, { p[1], p[2], p[3] + s[3] }, { s[1], 0, 0 }, { 0, s[2], 0 }, mix(k, 14), thin) .. face(V, { p[1] + s[1], p[2], p[3] }, { 0, s[2], 0 }, { 0, 0, s[3] }, mix(k, 32), thin) .. face(V, { p[1], p[2] + s[2], p[3] }, { s[1], 0, 0 }, { 0, 0, s[3] }, mix(k, 50), thin) end
local function flat(T, x, y, w, k) local t = {}; for _, b in ipairs(T) do t[#t + 1] = ('<rect x="%s" y="%s" width="%s" height="%s" style="fill:%s;stroke:var(--ink);stroke-width:1.5"/>'):format(n(x + w * b.p[2]), n(y + w * b.p[1]), n(w * b.s[2]), n(w * b.s[1]), mix(k and k(b) or 1, 22)) end; return table.concat(t) end
local function lines(A, x, y, w) local t = {}; for i = 0, A[1] do t[#t + 1] = ('M%s %sh%s'):format(n(x), n(y + w * i), n(w * A[2])) end; for i = 0, A[2] do t[#t + 1] = ('M%s %sv%s'):format(n(x + w * i), n(y), n(w * A[1])) end; return '<path d="' .. table.concat(t) .. '" style="fill:none;stroke:var(--soft);stroke-width:.5"/>' end

local a, six, body = { 1, 2, 4 }, {}, {}; for _, p in ipairs(perms(3)) do six[#six + 1] = { a[p[1]], a[p[2]], a[p[3]] } end; table.sort(six, function(p, q) return p[3] * 100 + p[2] * 10 + p[1] < q[3] * 100 + q[2] * 10 + q[1] end); assert(#six == 6)
for i, s in ipairs(six) do local col, row, u = (i - 1) % 3, (i - 1) // 3, 14; local cx, hi = 53 + 106 * col, row == 0 and 66 or 178; local top = -s[3] * u; local bottom = (s[1] + s[2]) * Y * u; body[#body + 1] = solid(view(cx - (s[2] - s[1]) * X * u / 2, hi - (top + bottom) / 2, u), { p = { 0, 0, 0 }, s = s }, 1, true) end
write('bricks-turns', 316, 232, 'One brick with the sides 1, 2 and 4, drawn six times, once for each way to turn it. In the upper row it lies low. In the lower row it stands higher.', body, 'A brick of 1 by 2 by 4, turned in all six ways. Its sides stay parallel to the sides of the box.')

local A = { 3, 4, 4 }; local yes, s = multiple(a, A); assert(yes); local lay = { a[s[1]], a[s[2]], a[s[3]] }; local T = rows(lay, A); assert(fills(a, A, T)); body = {}; local V = view(158, 82, 19)
for _, b in ipairs(T) do body[#body + 1] = solid(V, b, 1, true) end
write('bricks-rows', 316, 158, 'A box with the sides ' .. by(A) .. '. It is filled with ' .. #T .. ' bricks of 1 by 2 by 4, and all of them lie the same way.', body, ('The easy way. A box of %s is a multiple of the brick 1 by 2 by 4, because 1 divides 3, 2 divides 4 and 4 divides 4. So %d bricks fill it, all lying the same way.'):format(by(A), #T))

local shows = { { 1, 2, 4 }, { 1, 5, 5 }, { 2, 6, 12 }, { 1, 2, 3 }, { 2, 3, 6 } }; body = {}; local said = {}
for i, b in ipairs(shows) do local y = 24 + 34 * (i - 1); local h, why = harmonic(b), nil; for j = 1, 3 do body[#body + 1] = ('<circle cx="%d" cy="%d" r="13" style="fill:none;stroke:var(--ink);stroke-width:1.2"/>'):format(24 + 56 * (j - 1), y) .. L.text(24 + 56 * (j - 1), y + 4.5, tostring(b[j]), 'middle') end
  for j = 1, 2 do local x = 24 + 56 * (j - 1); local d = divides(b[j], b[j + 1]); if not d then why = b[j] .. ' does not divide ' .. b[j + 1] end; body[#body + 1] = ('<path d="M%d %dH%dM%d %dl-5 -4m5 4l-5 4" style="fill:none;stroke:var(--ink);stroke-width:1.6%s"/>'):format(x + 16, y, x + 39, x + 39, y, d and '' or ';stroke-dasharray:3 3') .. (d and '' or ('<path d="M%d %dl10 14" style="stroke:var(--ink);stroke-width:2"/>'):format(x + 21, y - 7)) end
  assert(h == (why == nil)); body[#body + 1] = L.text(162, y + 4.5, h and 'harmonic' or 'not: ' .. why, 'start'); said[#said + 1] = by(b) .. (h and ' is harmonic' or ' is not, because ' .. why) end
write('bricks-harmonic', 316, 180, 'Five bricks, each with its three sides in order of size. ' .. table.concat(said, '. ') .. '.', body, 'The sides of five bricks, in order of size. An arrow means: divides. If all arrows hold, the brick is harmonic. One broken arrow is enough to break it.')

-- u bricks in a row, and v turned bricks: a box of u + v by u * v
local function strips(u, v) local T = {}; for i = 0, u - 1 do T[#T + 1] = { p = { 0, i * v }, s = { u, v } } end; for i = 0, v - 1 do T[#T + 1] = { p = { u, i * u }, s = { v, u } } end; assert(fills({ u, v }, { u + v, u * v }, T) and not multiple({ u, v }, { u + v, u * v })); return T end
T = strips(2, 3); local w = 30; local function which(b) return b.p[1] == 0 and 1 or 2 end
write('bricks-strips', 316, 184, 'A box seen from above, 5 rows of 6 cells and one cell high. The upper strip has 2 rows, and 2 bricks of 1 by 2 by 3 fill it. The lower strip has 3 rows, and 3 bricks fill it, turned the other way.', { flat(T, 82, 24, w, which), lines({ 5, 6 }, 82, 24, w), L.text(172, 16, '6', 'middle'), L.text(72, 24 + w + 4, '2', 'end'), L.text(72, 24 + 3.5 * w + 4, '3', 'end') },
  'The box of 1 by 5 by 6, seen from above. It is one cell high. Two bricks of 1 by 2 by 3 fill the upper strip, and three turned ones fill the lower strip. Neither 2 nor 3 divides 1 or 5.')

local C = { 6, 6, 6 }; assert(not multiple(a, C) and harmonic(a) and product(C) % product(a) == 0)
write('bricks-cube', 316, 186, ('A cube of 6 by 6 by 6 cells, and beside it one brick of 1 by 2 by 4. The volumes are %d and %d.'):format(product(C), product(a)), { solid(view(112, 92, 14), { p = { 0, 0, 0 }, s = C }, 2, true), solid(view(240, 112, 14), { p = { 0, 0, 0 }, s = { 1, 4, 2 } }, 1, true), L.text(256, 178, 'volume ' .. product(a), 'middle'), L.text(20, 178, 'volume ' .. product(C), 'start') },
  ('A cube of 6 by 6 by 6 and a brick of 1 by 2 by 4. The volume is %d times that of the brick. Still these bricks cannot fill the cube, because 4 divides none of its sides.'):format(product(C) // product(a)))

-- Four colours: the remainder of x + y + z after division by 4
local k = { 0, 0, 0, 0 }; for x = 0, 5 do for y = 0, 5 do for z = 0, 5 do local i = (x + y + z) % 4 + 1; k[i] = k[i] + 1 end end end
for _, s in ipairs(six) do for p = 0, 3 do local c = { 0, 0, 0, 0 }; for _, x in ipairs(cells({ p = { p, 0, 0 }, s = s })) do local i = (x[1] + x[2] + x[3]) % 4 + 1; c[i] = c[i] + 1 end; for i = 1, 4 do assert(c[i] == 2) end end end; assert(k[1] + k[2] + k[3] + k[4] == 216)
body = {}; for z = 0, 1 do local x0, W = 6 + 158 * z, 24; body[#body + 1] = L.text(x0 + 72, 14, z == 0 and 'bottom layer' or 'the layer above it', 'middle'); for r = 0, 5 do for c = 0, 5 do local i = (r + c + z) % 4; body[#body + 1] = ('<rect x="%d" y="%d" width="%d" height="%d" style="fill:%s;stroke:var(--soft);stroke-width:.5"/>'):format(x0 + W * c, 22 + W * r, W, W, mix(i, 26)) .. L.text(x0 + W * (c + .5), 22 + W * (r + .5) + 4.5, tostring(i), 'middle') end end end
write('bricks-colours', 316, 172, 'Two of the six layers of the cube, each with 6 by 6 cells. Each cell has a number from 0 to 3, the remainder of the sum of its three positions after division by 4. In the whole cube the numbers 0 to 3 occur ' .. k[1] .. ', ' .. k[2] .. ', ' .. k[3] .. ' and ' .. k[4] .. ' times.', body,
  ('Two of the six layers of the cube, in four colours. Every brick of 1 by 2 by 4 has two cells of each colour. But the whole cube has %d, %d, %d and %d cells of the colours 0, 1, 2 and 3.'):format(table.unpack(k)))

-- Small boxes in the plane, and a brick that is not harmonic
local two, most, mark, only2, no = { 2, 3 }, 10, {}, 0, 0; w = 17; body = {}
for r = 1, most do body[#body + 1] = L.text(82, 20 + w * r + 1, tostring(r), 'end') .. L.text(80 + w * (r - .5) + 8, 16, tostring(r), 'middle'); for c = 1, most do local B = { r, c }; local m, t = multiple(two, B), search(two, B); if t then assert(fills(two, B, t)) end; assert(not m or t); local x, y = 88 + w * (c - 1), 22 + w * (r - 1)
  if t and not m then only2 = only2 + 1 end; if not t then no = no + 1 end; body[#body + 1] = ('<rect x="%d" y="%d" width="%d" height="%d" rx="2" style="fill:%s;stroke:var(--soft);stroke-width:.7"/>'):format(x + 1, y + 1, w - 2, w - 2, t and mix(m and 1 or 2, m and 30 or 45) or 'none')
  if t then body[#body + 1] = m and ('<circle cx="%s" cy="%s" r="3" style="fill:var(--ink)"/>'):format(n(x + w / 2), n(y + w / 2)) or ('<path d="M%s %sl7 7m0 -7l-7 7" style="stroke:var(--ink);stroke-width:1.8"/>'):format(n(x + w / 2 - 3.5), n(y + w / 2 - 3.5)) end end end
assert(only2 > 0); write('bricks-plane', 316, 196, 'A table of the boxes in the plane with sides from 1 to 10. For the brick 2 by 3 a dot marks the multiples. A cross marks ' .. only2 .. ' boxes that can be filled and are not multiples, for example 5 by 6. The other ' .. no .. ' boxes are empty: they cannot be filled.', body,
  'The brick 2 by 3 in the plane, and boxes with sides from 1 to 10. Dot: a multiple. Cross: no multiple, but it can be filled. Empty: a program of ours tried every way and found none.')

if only == 'brick-strips' then local o = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }; for _, b in ipairs(strips(2, 3)) do for _, c in ipairs({ 'ft', 'sa' }) do o[#o + 1] = ('<rect class="%s" x="%s" y="%s" width="%s" height="%s" rx="2"/>'):format(c, n(33 + 16 * b.p[2]), n(11 + 16 * b.p[1]), n(16 * b.s[2] - 3), n(16 * b.s[1] - 3)) end end
  o[#o + 1] = '</svg>'; local m = assert(io.open('lean/motifs/brick-strips.svg', 'w')); m:write(table.concat(o, '\n'), '\n'); m:close(); print('wrote lean/motifs/brick-strips.svg') end
end
