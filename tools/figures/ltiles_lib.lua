-- The nine pictures of lean/explain/l-tiles.md and the small picture lean/motifs/l-tiles-turning.svg. The coverings of 4 by 4 and 7 by 7 are
-- read from lean/LeanBoard/Tromino/{Test,Rectangles}.lean, the others are made here. Every covering is tried again with the definitions of
-- lean/LeanBoard/Defs/LTiles.lean. Each picture has a small script l-tiles-*.lua that names it. A square is { row, column }, from 0.
local L = require('ns_lib')
return function(only)
local function write(name, ...) if name == only then L.write(name, ...) end end
local n = L.n
local function key(s) return s[1] .. ',' .. s[2] end
local function name(s) return '(' .. s[1] .. ', ' .. s[2] .. ')' end
local function block(r, c) return { { r, c }, { r, c + 1 }, { r + 1, c }, { r + 1, c + 1 } } end
local function tileOf(r, c, d) local t = {}; for i, s in ipairs(block(r, c)) do if i ~= d + 1 then t[#t + 1] = s end end; return { r = r, c = c, d = d, t[1], t[2], t[3] } end
local function covers(m, k, hole, T) local seen = { [key(hole)] = true }; for _, t in ipairs(T) do for i = 1, 3 do local s = t[i]; if s[1] < 0 or s[1] >= m or s[2] < 0 or s[2] >= k or seen[key(s)] then return false end; seen[key(s)] = true end end; local c = 0; for _ in pairs(seen) do c = c + 1 end; return c == m * k end
local function fromSquares(q) local r, c = math.min(q[1][1], q[2][1], q[3][1]), math.min(q[1][2], q[2][2], q[3][2]); for d = 0, 3 do local t = tileOf(r, c, d); local ok = true; for i = 1, 3 do local f = false; for j = 1, 3 do if key(t[i]) == key(q[j]) then f = true end end; ok = ok and f end; if ok then return t end end; error('no L') end
local function part(s, r, c) return (s[1] >= r and 2 or 0) + (s[2] >= c and 1 or 0) end
local function quarters(k, hole, r, c, out) out = out or {}; r, c = r or 0, c or 0; if k == 1 then return out end; local h = k // 2; local mid, d = block(r + h - 1, c + h - 1), part(hole, r + h, c + h); out[#out + 1] = tileOf(r + h - 1, c + h - 1, d)
  for i = 0, 3 do quarters(h, i == d and hole or mid[i + 1], r + (i > 1 and h or 0), c + (i % 2 == 1 and h or 0), out) end; return out end
-- A covering by trial, or nil. The squares are tried row by row along the shorter side, and a set of open squares that failed once is not tried again.
local search; function search(m, k, hole) if k > m then local T = search(k, m, { hole[2], hole[1] }); if not T then return end; for i, t in ipairs(T) do T[i] = tileOf(t.c, t.r, ({ [0] = 0, 2, 1, 3 })[t.d]) end; assert(covers(m, k, hole, T)); return T end
  local full, T, failed = { [hole[1] * k + hole[2]] = true }, {}, {}
  local function at(s) if s[1] >= 0 and s[1] < m and s[2] >= 0 and s[2] < k then return s[1] * k + s[2] end end
  local function go(i) while i < m * k and full[i] do i = i + 1 end; if i == m * k then return true end; local r, c = i // k, i % k
    local open = { i }; for j = i, i + 2 * k do if full[j] then open[#open + 1] = j end end; open = table.concat(open, ' ') .. (hole[1] * k + hole[2] >= i and ' h' or ''); if failed[open] then return false end
    for _, o in ipairs({ { r, c, 1 }, { r, c, 2 }, { r, c, 3 }, { r, c - 1, 0 } }) do local t = tileOf(o[1], o[2], o[3]); local a, b, d = at(t[1]), at(t[2]), at(t[3])
      if a and b and d and not (full[a] or full[b] or full[d]) then full[a], full[b], full[d] = true, true, true; T[#T + 1] = t; if go(i + 1) then return true end; T[#T] = nil; full[a], full[b], full[d] = nil, nil, nil end end; failed[open] = true; return false end
  if go(0) then assert(covers(m, k, hole, T)); return T end end
local function always(m, k) return m * k % 3 == 1 and m ~= 5 and (m ~= 2 or k == 2) end
local function file(f) local h = assert(io.open('lean/LeanBoard/Tromino/' .. f .. '.lean')); local s = h:read('a'); h:close(); return s end

-- A board with its corner at (x, y) and squares of side w
local function board(m, k, x, y, w) local b = {}
  local d = {}; for i = 0, m do d[#d + 1] = ('M%s %sh%s'):format(n(x), n(y + i * w), n(k * w)) end; for i = 0, k do d[#d + 1] = ('M%s %sv%s'):format(n(x + i * w), n(y), n(m * w)) end
  b.grid = '<path d="' .. table.concat(d) .. '" style="fill:none;stroke:var(--line)"/>'
  local function one(t) local e = w / 11; local q = {}; for i, p in ipairs({ { e, e }, { 2 * w - e, e }, { 2 * w - e, w - e }, { w - e, w - e }, { w - e, 2 * w - e }, { e, 2 * w - e } }) do q[i] = { x + w * t.c + (t.d % 2 == 1 and p[1] or 2 * w - p[1]), y + w * t.r + (t.d > 1 and p[2] or 2 * w - p[2]) } end; return L.path(q, true) end
  function b.tiles(T, more) local p = {}; for i, t in ipairs(T) do p[i] = one(t) end; return '<path d="' .. table.concat(p) .. '" style="stroke:var(--ink);stroke-width:1.4;stroke-linejoin:round;' .. (more or 'fill:var(--ink);fill-opacity:.1') .. '"/>' end
  function b.hole(s) local X, Y, h = x + w * (s[2] + .5), y + w * (s[1] + .5), w * .28; return ('<path d="M%s %sL%s %sM%s %sL%s %s" style="fill:none;stroke:var(--ink);stroke-width:2.6"/>'):format(n(X - h), n(Y - h), n(X + h), n(Y + h), n(X - h), n(Y + h), n(X + h), n(Y - h)) end
  function b.mark(s, r, full) return ('<circle cx="%s" cy="%s" r="%s" style="fill:var(--%s);stroke:var(--ink);stroke-width:1.4"/>'):format(n(x + w * (s[2] + .5)), n(y + w * (s[1] + .5)), n(r), full and 'ink' or 'bg') end
  return b end
local STRONG = 'fill:var(--ink);fill-opacity:.5'
local function cut(x, y, X, Y) return ('<path d="M%s %sL%s %s" style="fill:none;stroke:var(--ink);stroke-width:1.4;stroke-dasharray:5 4"/>'):format(n(x), n(y), n(X), n(Y)) end
local function tell(T) local o = {}; for i, t in ipairs(T) do o[i] = name(t[1]) .. ' ' .. name(t[2]) .. ' ' .. name(t[3]) end; return table.concat(o, '; ') end

local b, l, r; local body = {}
for d = 0, 3 do b = board(2, 2, 12, 12 + 44 * d, 18); body[#body + 1] = b.tiles({ tileOf(0, 0, d) }) end
b = board(4, 4, 118, 12, 42); body[#body + 1] = b.grid .. b.hole({ 1, 2 })
write('l-tiles-shape', 310, 192, 'On the left the four ways in which an L-shaped tile of three squares can lie. On the right an empty board of 4 by 4. A cross marks the missing square, in the second row and the third column.', body,
  'Left: one tile, turned in all four ways. Right: a board of 4 by 4. The cross marks the missing square. Can five tiles cover the rest?')

local w, x, y, said, cells = 20, 40, 34, {}, {}; body = {}
for k = 2, 14 do body[#body + 1] = L.text(x + w * (k - 2) + w / 2, 28, tostring(k), 'middle') end; body[#body + 1] = L.text(170, 12, 'n columns', 'middle'); body[#body + 1] = L.text(2, 28, 'm rows')
for m = 2, 8 do body[#body + 1] = L.text(34, y + w * (m - 1) - 5, tostring(m), 'end'); for k = m, 14 do local X, Y = x + w * (k - 2), y + w * (m - 2); cells[#cells + 1] = ('M%s %sh%dv%dh-%dz'):format(n(X + 1), n(Y + 1), w - 2, w - 2, w - 2)
  if always(m, k) then said[#said + 1] = m .. ' by ' .. k; body[#body + 1] = ('<circle cx="%s" cy="%s" r="5" style="fill:var(--ink);stroke:none"/>'):format(n(X + w / 2), n(Y + w / 2)) end end end
body[#body + 1] = '<path d="' .. table.concat(cells) .. '" style="fill:none;stroke:var(--line)"/>'
if only == 'l-tiles-table' then for m = 2, 8 do for k = m, 14 do local all = true; if m * k % 3 == 1 then for i = 0, m - 1 do for j = 0, k - 1 do if all and not search(m, k, { i, j }) then all = false end end end else all = false end; assert(all == always(m, k), m .. ' by ' .. k) end end end
write('l-tiles-table', 310, 180, 'A table of the boards with 2 to 8 rows and up to 14 columns, for m at most n. These are covered whichever square is missing: ' .. table.concat(said, ', ') .. '. The others are not.', body,
  'The boards with m rows and n columns, for m at most n. A dot: every missing square works. An empty box: some missing square does not.')

local hole = { 2, 5 }; local T = quarters(8, hole); assert(#T == 21 and covers(8, 8, hole, T)); local middle = { T[1] }
l, r = board(8, 8, 8, 24, 17), board(8, 8, 166, 24, 17); local rest = {}; for i = 1, 3 do rest[i] = r.hole(T[1][i]) end
write('l-tiles-quarters', 310, 172, 'The board of 8 by 8, twice. Left, two dashed lines cut it into four quarters of 4 by 4. The missing square is in the upper right quarter. Right, a tile in the middle covers one square of each of the other three quarters. Now each quarter has one square that needs no more covering.',
  { L.text(76, 15, 'one missing square', 'middle'), L.text(234, 15, 'one in each quarter', 'middle'), l.grid, l.hole(hole), cut(76, 20, 76, 166), cut(4, 92, 148, 92), r.grid, r.tiles(middle, STRONG), r.hole(hole), cut(234, 20, 234, 166), cut(162, 92, 306, 92) },
  'Left: the board of 8 by 8, cut into quarters. Right: one tile in the middle takes a square from each quarter without the cross.')

b = board(8, 8, 67, 8, 22); rest = {}; for i = 2, #T do rest[#rest + 1] = T[i] end
write('l-tiles-eight', 310, 192, 'The board of 8 by 8 without the square ' .. name(hole) .. ', covered by 21 tiles. The dark tile is the one in the middle. The tiles: ' .. tell(T) .. '.', { b.grid, b.tiles(rest), b.tiles(middle, STRONG), b.hole(hole) },
  ('The whole board of 8 by 8, with %d tiles. The dark one is the tile in the middle. In each quarter the same was done again.'):format(#T))

-- 5 rows: the tile on the first square of the middle row lies in the upper or in the lower block
local bad = { 2, 1 }; for k = 5, 8, 3 do assert(not search(5, k, bad)) end; local ways = {}
for rr = 1, 2 do for d = 0, 3 do local t = tileOf(rr, 0, d); local on, off = false, false; for i = 1, 3 do if key(t[i]) == '2,0' then on = true end; if key(t[i]) == key(bad) then off = true end end; if on and not off then ways[#ways + 1] = t end end end
assert(#ways == 2); l, r = board(5, 5, 8, 24, 27), board(5, 5, 167, 24, 27); local dead = { { 0, 0 }, { 4, 0 } }
for i, t in ipairs(ways) do for d = 0, 3 do for rr = 0, 3 do local u = tileOf(rr, 0, d); local on, hit = false, false; for a = 1, 3 do if key(u[a]) == key(dead[i]) then on = true end; for c = 1, 3 do if key(u[a]) == key(t[c]) then hit = true end end end; assert(not on or hit) end end end
write('l-tiles-five', 310, 168, 'The board of 5 by 5, twice. The second square of the middle row is missing. The tile on the first square of this row can go up, as on the left, or down, as on the right. Then no tile fits on the corner with the ring.', { L.text(75, 15, 'up', 'middle'), L.text(234, 15, 'down', 'middle'), l.grid, l.tiles({ ways[1] }), l.hole(bad), l.mark(dead[1], 7), r.grid, r.tiles({ ways[2] }), r.hole(bad), r.mark(dead[2], 7) },
  'The first square of the middle row can be covered in two ways only. Each of them cuts off a corner, marked with a ring. No tile fits there.')

local gap = { 0, 2 }; assert(not search(2, 5, gap) and not search(2, 8, gap)); local over = tileOf(0, 1, 1); assert(key(over[1]) == '0,1' and key(over[2]) == '1,1' and key(over[3]) == '1,2')
b = board(2, 8, 11, 8, 36); local r2 = board(2, 8, 11, 104, 36); local four, two = {}, {}; for _, s in ipairs({ { 0, 0 }, { 0, 1 }, { 1, 0 }, { 1, 1 } }) do four[#four + 1] = b.mark(s, 5, true) end; for _, s in ipairs({ { 0, 0 }, { 1, 0 } }) do two[#two + 1] = r2.mark(s, 5, true) end
write('l-tiles-two', 310, 184, 'A board with 2 rows and 8 columns, twice. The third square of the first row is missing. Above, no tile reaches over, and four squares are left at the left end. Below, one tile reaches over, and two squares are left.', { b.grid, table.concat(four), b.hole(gap), r2.grid, r2.tiles({ over }), table.concat(two), r2.hole(gap) },
  'Two rows. Above: four squares lie to the left of the missing one. Below: the only tile that reaches over leaves two of them.')

-- 4 by 7: a strip with 3 columns, and the written covering of 4 by 4 from Test.lean
local test, F = file('Test'), {}; for a, a2, c, c2, e, e2 in test:sub(assert(test:find('def tiles4x4 :', 1, true)), test:find('theorem board_4x4_explicit', 1, true)):gmatch('{%((%d), (%d)%), %((%d), (%d)%), %((%d), (%d)%)}') do F[#F + 1] = fromSquares({ { tonumber(a), tonumber(a2) }, { tonumber(c), tonumber(c2) }, { tonumber(e), tonumber(e2) } }) end
local h4 = { 1, 2 }; assert(#F == 5 and covers(4, 4, h4, F)); local strip = { tileOf(0, 4, 3), tileOf(0, 5, 0), tileOf(2, 4, 3), tileOf(2, 5, 0) }; local all = {}; for _, t in ipairs(F) do all[#all + 1] = t end; for _, t in ipairs(strip) do all[#all + 1] = t end; assert(covers(4, 7, h4, all))
b = board(4, 7, 29, 24, 36)
write('l-tiles-strip', 310, 178, 'The board of 4 by 7 without the square ' .. name(h4) .. '. A dashed line cuts off the last three columns. Four tiles cover this strip, two for each block of 2 by 3. Five tiles cover the rest, a board of 4 by 4 without one square.', { L.text(101, 15, '4 by 4', 'middle'), L.text(227, 15, 'a strip', 'middle'), b.grid, b.tiles(F), b.tiles(strip, 'fill:none'), b.hole(h4), cut(173, 18, 173, 174) },
  'The board of 4 by 7. The strip of three columns on the right is covered by its own tiles. On the left is a board of 4 by 4 without one square.')

local V, h7 = {}, { 3, 3 }; for a, c, d in assert(file('Rectangles'):match('def base_7_3_3 [^\n]*:= %[([^%]]*)%]')):gmatch('%((%d+), (%d+), (%d+)%)') do V[#V + 1] = tileOf(tonumber(a), tonumber(c), tonumber(d)) end; assert(#V == 16 and covers(7, 7, h7, V))
b = board(7, 7, 71, 8, 24)
write('l-tiles-seven', 310, 184, 'The board of 7 by 7 without the square in the middle, covered by 16 tiles: ' .. tell(V) .. '.', { b.grid, b.tiles(V), b.hole(h7) },
  ('The board of 7 by 7 without its middle square. The %d tiles are written out in our Lean file.'):format(#V))

b = board(5, 5, 75, 8, 32); body = { b.grid }; local good = {}; for i = 0, 4 do for j = 0, 4 do if search(5, 5, { i, j }) then good[#good + 1] = name({ i, j }); body[#body + 1] = b.mark({ i, j }, 6, true); assert(i % 2 == 0 and j % 2 == 0) end end end; assert(#good == 9)
write('l-tiles-which', 310, 176, 'The board of 5 by 5. Nine squares have a dot: ' .. table.concat(good, ', ') .. '. If one of these is missing, the rest can be covered. If one of the other sixteen is missing, it cannot.', body,
  ('The board of 5 by 5. A dot: if this square is missing, the rest can be covered. That is so for %d squares, and not for the other %d.'):format(#good, 25 - #good))

if only == 'l-tiles-turning' then b = board(2, 2, 0, 0, 1); local o = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }
  for d = 0, 3 do local X, Y, k = 34 + 50 * (d % 2), 6 + 46 * (d // 2), 21; local q = {}; for i, p in ipairs({ { 0, 0 }, { 2 * k, 0 }, { 2 * k, k }, { k, k }, { k, 2 * k }, { 0, 2 * k } }) do q[i] = { X + (d % 2 == 1 and p[1] or 2 * k - p[1]), Y + (d > 1 and p[2] or 2 * k - p[2]) } end; o[#o + 1] = '<path class="ft" d="' .. L.path(q, true) .. '"/>\n<path class="sa" d="' .. L.path(q, true) .. '"/>' end
  o[#o + 1] = '</svg>'; local m = assert(io.open('lean/motifs/l-tiles-turning.svg', 'w')); m:write(table.concat(o, '\n'), '\n'); m:close() end
end
