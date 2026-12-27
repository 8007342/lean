-- The eight pictures of lean/explain/knight-tour.md and the small picture lean/motifs/knight-loop.svg. The tours are read from
-- lean/LeanBoard/Knight/{Tour,Large,All}.lean, and each square and each move is tried again here with the definitions of
-- lean/LeanBoard/Defs/KnightTour.lean. Each picture has a small script knight-tour-*.lua that names it. A square is { row, column }, from 0.
local L = require('ns_lib')
return function(only)
local function write(name, ...) if name == only then L.write(name, ...) end end
local n = L.n
local function key(s) return s[1] .. ',' .. s[2] end
local function name(s) return '(' .. s[1] .. ', ' .. s[2] .. ')' end
local function move(s, t) local x, y = math.abs(s[1] - t[1]), math.abs(s[2] - t[2]); return x == 1 and y == 2 or x == 2 and y == 1 end
local function squares(m, k) local o = {}; for r = 0, m - 1 do for c = 0, k - 1 do o[#o + 1] = { r, c } end end; return o end
local function isTour(m, k, T) local seen = {}; if #T ~= m * k then return false end
  for i, s in ipairs(T) do if s[1] >= m or s[2] >= k or seen[key(s)] or i > 1 and not move(T[i - 1], s) then return false end; seen[key(s)] = true end; return true end
local function isClosed(m, k, T) return isTour(m, k, T) and move(T[#T], T[1]) end
local function read(file, start, first) local f = assert(io.open('lean/LeanBoard/Knight/' .. file .. '.lean')); local s = f:read('a'); f:close(); local at = assert(s:find(start, 1, true), start)
  local T = { first }; for r, c in assert(s:match('%[(%(%d+, %d+%)[^%]]*)%]', at)):gmatch('%((%d+), (%d+)%)') do T[#T + 1] = { tonumber(r), tonumber(c) } end; return T end

-- A board with its corner at (x, y) and squares of side w
local function board(m, k, x, y, w) local b = { w = w }; function b.at(s) return x + w * s[2] + w / 2, y + w * s[1] + w / 2 end
  local d = {}; for i = 0, m do d[#d + 1] = ('M%s %sh%s'):format(n(x), n(y + i * w), n(k * w)) end; for i = 0, k do d[#d + 1] = ('M%s %sv%s'):format(n(x + i * w), n(y), n(m * w)) end
  b.grid = '<path d="' .. table.concat(d) .. '" style="fill:none;stroke:var(--line)"/>'
  function b.fill(test) local o = {}; for _, s in ipairs(squares(m, k)) do if test(s) then o[#o + 1] = ('M%s %sh%sv%sh-%sz'):format(n(x + w * s[2]), n(y + w * s[1]), n(w), n(w), n(w)) end end; return '<path d="' .. table.concat(o) .. '" style="fill:var(--ink);fill-opacity:.12;stroke:none"/>' end
  function b.line(T, more) local p = {}; for i, s in ipairs(T) do p[i] = { b.at(s) } end; return '<path d="' .. L.path(p) .. '" style="fill:none;stroke:var(--ink);stroke-linejoin:round;' .. (more or 'stroke-width:1.6') .. '"/>' end
  function b.disc(s, r, full) local X, Y = b.at(s); return ('<circle cx="%s" cy="%s" r="%s" style="fill:var(--%s);stroke:var(--ink);stroke-width:1.6"/>'):format(n(X), n(Y), n(r), full and 'ink' or 'bg') end
  return b end
local DASH, THICK = 'stroke-width:1.6;stroke-dasharray:4 4', 'stroke-width:3.4'
local function names(T) local o = {}; for i, s in ipairs(T) do o[i] = name(s) end; return table.concat(o, ', ') end

local six = read('Tour', 'def six :'); assert(isClosed(6, 6, six)); local b = board(6, 6, 71, 8, 28)
write('knight-tour-six', 310, 184, ('A line through the %d squares of a board of 6 by 6. It starts on %s, ends on %s, and a dashed line leads back to the start. In order: %s.'):format(#six, name(six[1]), name(six[#six]), names(six)),
  { b.grid, b.line(six), b.line({ six[#six], six[1] }, DASH), b.disc(six[1], 4.5, true), b.disc(six[#six], 4.5) },
  'A closed tour of 6 by 6. It starts at the full dot and ends at the ring. The dashed line is the move back to the start.')

local function has(m, k) return not (m * k % 2 == 1 or m == 1 or m == 2 or m == 4 or m == 3 and (k == 4 or k == 6 or k == 8)) end
local body, said, w, x, y, cells = {}, {}, 21, 44, 32, {}
for k = 1, 12 do body[#body + 1] = L.text(x + w * k - w / 2, 26, tostring(k), 'middle') end; body[#body + 1] = L.text(170, 11, 'n columns', 'middle'); body[#body + 1] = L.text(2, 26, 'm rows')
for m = 1, 6 do body[#body + 1] = L.text(38, y + w * m - 6, tostring(m), 'end'); for k = m, 12 do local X, Y = x + w * (k - 1), y + w * (m - 1); cells[#cells + 1] = ('M%s %sh%dv%dh-%dz'):format(n(X + 1), n(Y + 1), w - 2, w - 2, w - 2)
  if has(m, k) then said[#said + 1] = m .. ' by ' .. k; body[#body + 1] = ('<circle cx="%s" cy="%s" r="5" style="fill:var(--ink);stroke:none"/>'):format(n(X + w / 2), n(Y + w / 2)) end end end
body[#body + 1] = '<path d="' .. table.concat(cells) .. '" style="fill:none;stroke:var(--line)"/>'
write('knight-tour-table', 310, 164, 'A table of the boards with up to 6 rows and 12 columns, for m at most n. There is a closed tour on these: ' .. table.concat(said, ', ') .. '. There is none on the others.', body,
  'The boards with m rows and n columns, for m at most n. A dot: there is a closed tour. An empty box: there is none.')

local five = read('Tour', 'def five :'); assert(isTour(5, 5, five) and not isClosed(5, 5, five)); local function corner(s) return (s[1] + s[2]) % 2 == 0 end
local dark = 0; for _, s in ipairs(squares(5, 5)) do if corner(s) then dark = dark + 1 end end; assert(corner(five[1]) and corner(five[#five])); for i = 2, #five do assert(corner(five[i]) ~= corner(five[i - 1])) end
b = board(5, 5, 75, 8, 32)
write('knight-tour-five', 310, 176, ('A tour on a board of 5 by 5 in two colours. %d squares have the colour of the corner, and %d have the other. The tour starts on %s and ends on %s, both with the colour of the corner. In order: %s.'):format(dark, 25 - dark, name(five[1]), name(five[#five]), names(five)),
  { b.fill(corner), b.grid, b.line(five), b.disc(five[1], 4.5, true), b.disc(five[#five], 4.5) },
  ('A tour of 5 by 5, from the full dot to the ring. The colour of the corner has %d squares, and the other one has %d. Each move changes the colour.'):format(dark, 25 - dark))

local function outer(s) return s[1] == 0 or s[1] == 3 end
for _, s in ipairs(squares(4, 6)) do for _, t in ipairs(squares(4, 6)) do if move(s, t) then assert(corner(s) ~= corner(t)); assert(not (outer(s) and outer(t))) end end end
local l, r = board(4, 6, 12, 26, 22), board(4, 6, 166, 26, 22)
write('knight-tour-four', 310, 122, 'The board with 4 rows and 6 columns, twice. Left, in the two colours of a chessboard. Right, the two outer rows are grey and the two inner rows are white.', { l.fill(corner), l.grid, r.fill(outer), r.grid, L.text(78, 17, 'like a chessboard', 'middle'), L.text(232, 17, 'outer and inner rows', 'middle') },
  'Four rows, coloured in two ways. Left, every move changes the colour. Right, no move goes from grey to grey.')

-- The pieces that are left without some squares
local function parts(m, k, gone) local left, out, g = {}, {}, {}; for _, s in ipairs(gone) do g[key(s)] = true end; for _, s in ipairs(squares(m, k)) do if not g[key(s)] then left[#left + 1] = s end end; local seen = {}
  for _, s in ipairs(left) do if not seen[key(s)] then local p = { s }; seen[key(s)] = true; local i = 1; while p[i] do for _, t in ipairs(left) do if not seen[key(t)] and move(p[i], t) then seen[key(t)] = true; p[#p + 1] = t end end; i = i + 1 end; out[#out + 1] = p end end
  table.sort(out, function(a, c) return #a < #c end); return out end
local gone = { { 0, 1 }, { 2, 1 } }; local P = parts(3, 4, gone); assert(#P == 3 and #P > #gone and #parts(3, 6, { { 0, 2 }, { 2, 2 } }) == 3)
b = board(3, 4, 67, 8, 44); body, said = { b.grid }, {}
for i, p in ipairs(P) do for j, s in ipairs(p) do for h = j + 1, #p do if move(s, p[h]) then body[#body + 1] = b.line({ s, p[h] }) end end end; said[i] = 'Piece ' .. ('ABC'):sub(i, i) .. ': ' .. names(p) .. '.' end
for i, p in ipairs(P) do for _, s in ipairs(p) do local X, Y = b.at(s); body[#body + 1] = b.disc(s, 11); body[#body + 1] = L.text(X, Y + 5, ('ABC'):sub(i, i), 'middle') end end
for _, s in ipairs(gone) do local X, Y = b.at(s); body[#body + 1] = ('<path d="M%s %sl16 16M%s %sl16 -16" style="fill:none;stroke:var(--ink);stroke-width:3"/>'):format(n(X - 8), n(Y - 8), n(X - 8), n(Y + 8)) end
write('knight-tour-pieces', 310, 148, 'The board with 3 rows and 4 columns. The squares ' .. names(gone) .. ' are taken away. ' .. table.concat(said, ' '), body,
  'The board of 3 by 4 without the two squares with a cross. All moves that are left are drawn. There are three pieces: A, B and C.')

-- 3 by 8: the moves that a closed tour must have. We go through all ways to choose two moves at each square, as long as no loop closes too early
local S, near = squares(3, 8), {}; for i, s in ipairs(S) do near[i] = {}; for j, t in ipairs(S) do if move(s, t) then near[i][#near[i] + 1] = j end end end
local edges, deg, left, loops = {}, {}, {}, {}
for i in ipairs(S) do deg[i] = 0; left[i] = #near[i]; for _, j in ipairs(near[i]) do if i < j then edges[#edges + 1] = { i, j } end end end
local take, full = {}, 0
local function component(i) local seen, q = { [i] = true }, { i }; local h = 1; while q[h] do for e in pairs(take) do local a, c = e[1], e[2]; if a == q[h] and not seen[c] then seen[c] = true; q[#q + 1] = c elseif c == q[h] and not seen[a] then seen[a] = true; q[#q + 1] = a end end; h = h + 1 end; return q, seen end
local function search(k) for i in ipairs(S) do if deg[i] > 2 or left[i] < 2 then return end end; local e = edges[k]; if not e then
    local q = component(1); if #q == #S then full = full + 1 end; loops[#loops + 1] = q; return end
  take[e] = true; deg[e[1]] = deg[e[1]] + 1; deg[e[2]] = deg[e[2]] + 1; search(k + 1); take[e] = nil; deg[e[1]] = deg[e[1]] - 1; deg[e[2]] = deg[e[2]] - 1
  left[e[1]] = left[e[1]] - 1; left[e[2]] = left[e[2]] - 1; search(k + 1); left[e[1]] = left[e[1]] + 1; left[e[2]] = left[e[2]] + 1 end
if only == 'knight-tour-eight' then
  search(1); assert(full == 0 and #loops > 0) -- no way gives one loop through all squares
  -- one of the loops of 18 squares, by the steps of the page; and the six squares that it leaves out
  local loop = { { 0, 0 }, { 1, 2 }, { 2, 0 }, { 0, 1 }, { 1, 3 }, { 0, 5 }, { 1, 7 }, { 2, 5 }, { 0, 6 }, { 2, 7 }, { 1, 5 }, { 0, 7 }, { 2, 6 }, { 1, 4 }, { 2, 2 }, { 1, 0 }, { 0, 2 }, { 2, 1 } }
  local on = {}; for i, s in ipairs(loop) do assert(move(s, loop[i % #loop + 1]) and not on[key(s)]); on[key(s)] = true end; local out = {}; for _, s in ipairs(S) do if not on[key(s)] then out[#out + 1] = s end end; assert(#loop == 18 and #out == 6)
  b = board(3, 8, 11, 8, 36); loop[#loop + 1] = loop[1]; body = { b.grid, b.line(loop) }; for i = 1, 18 do body[#body + 1] = b.disc(loop[i], 3, true) end; for _, s in ipairs(out) do body[#body + 1] = b.disc(s, 8) end
  write('knight-tour-eight', 310, 124, 'The board with 3 rows and 8 columns. A closed line goes through 18 squares, and it is complete. Six squares are left out: ' .. names(out) .. '.', body,
    'Three rows and eight columns. Near the two short sides the moves are forced. They close to a loop of 18 squares, and the six rings are left out.')
end

local A = read('Large', 'theorem closed_six_five :', { 0, 0 }); assert(isClosed(6, 5, A)); local p, X, Y = 5, { 1, 3 }, { 3, 4 }
local function eq(s, t) return key(s) == key(t) end; local at; for i = 1, #A - 1 do if eq(A[i], X) and eq(A[i + 1], Y) or eq(A[i], Y) and eq(A[i + 1], X) then at = i end end; assert(at)
local M = {}; for i, s in ipairs(A) do M[i] = { s[1], s[2] + p } end; local T, fwd = {}, eq(A[at], X)
for i = 1, at do T[#T + 1] = A[i] end; for i = 1, #M do T[#T + 1] = M[fwd and i or #M + 1 - i] end; for i = at + 1, #A do T[#T + 1] = A[i] end; assert(isClosed(6, 10, T))
local function steps(bd, C, skip) local o, run = {}, {}; for i, s in ipairs(C) do local t = C[i % #C + 1]; run[#run + 1] = s; local miss = false; for _, e in ipairs(skip) do if eq(s, e[1]) and eq(t, e[2]) or eq(s, e[2]) and eq(t, e[1]) then miss = true end end; if miss then if #run > 1 then o[#o + 1] = bd.line(run) end; run = {} elseif i == #C then run[#run + 1] = t; o[#o + 1] = bd.line(run) end end; return table.concat(o) end
local out1, out2, in1, in2 = { X, Y }, { A[#A], A[1] }, { X, M[1] }, { Y, M[#M] }; assert(move(in1[1], in1[2]) and move(in2[1], in2[2]))
l, r, b = board(6, 5, 20, 22, 24), board(6, 5, 170, 22, 24), board(6, 10, 35, 194, 24)
write('knight-tour-glue', 310, 344, 'Above, two boards with 6 rows and 5 columns, each with a closed tour. One step of each is dashed: ' .. names(out1) .. ' on the left one, and ' .. names(out2) .. ' on the right one. Below, one board with 6 rows and 10 columns. The columns of the right board have moved on by 5. Two thick steps lead over the border: from ' .. name(in1[1]) .. ' to ' .. name(in1[2]) .. ', and from ' .. name(in2[1]) .. ' to ' .. name(in2[2]) .. '.',
  { L.text(155, 15, 'before', 'middle'), l.grid, r.grid, steps(l, A, { out1 }), steps(r, A, { out2 }), l.line(out1, DASH), r.line(out2, DASH), L.text(155, 187, 'after', 'middle'), b.grid, steps(b, T, { in1, in2 }), b.line(in1, THICK), b.line(in2, THICK) },
  'Above: two closed tours of 6 by 5. The two dashed steps are taken out. Below: two new steps, drawn thick, make one closed tour of 6 by 10.')

-- 3 rows: the tour of 3 by 10 loses the step (2, 8), (0, 9), and the strip of 3 by 4 goes in between
local ten, strip = read('All', 'def tourTen :'), read('All', 'def strip :'); assert(isClosed(3, 10, ten) and isTour(3, 4, strip) and not isClosed(3, 4, strip)); local u, v = { 2, 8 }, { 0, 9 }; local cutAt
for i = 1, #ten - 1 do if eq(ten[i], u) and eq(ten[i + 1], v) or eq(ten[i], v) and eq(ten[i + 1], u) then cutAt = i end end; assert(cutAt); local S2, W = {}, {}; for i, s in ipairs(strip) do S2[i] = { s[1], s[2] + 10 } end; fwd = eq(ten[cutAt], u)
for i = 1, cutAt do W[#W + 1] = ten[i] end; for i = 1, #S2 do W[#W + 1] = S2[fwd and i or #S2 + 1 - i] end; for i = cutAt + 1, #ten do W[#W + 1] = ten[i] end; assert(isClosed(3, 14, W)); local n1, n2 = { u, S2[1] }, { v, S2[#S2] }; assert(move(n1[1], n1[2]) and move(n2[1], n2[2]))
local again = false; for i = 1, #strip - 1 do if eq(strip[i], { 0, 3 }) and eq(strip[i + 1], { 2, 2 }) then again = true end end; assert(again)
l, r, b = board(3, 10, 8, 22, 20), board(3, 4, 222, 22, 20), board(3, 14, 15, 116, 20)
write('knight-tour-strip', 310, 186, 'Above, the board of 3 by 10 with a closed tour, and beside it a strip of 3 by 4 with a tour from ' .. name(strip[1]) .. ' to ' .. name(strip[#strip]) .. ', which is not closed. One step of the closed tour is dashed, from ' .. name(u) .. ' to ' .. name(v) .. '. Below, one board of 3 by 14 with a closed tour. Two thick steps lead into the strip: from ' .. name(n1[1]) .. ' to ' .. name(n1[2]) .. ', and from ' .. name(n2[1]) .. ' to ' .. name(n2[2]) .. '.',
  { L.text(108, 15, '3 by 10', 'middle'), L.text(262, 15, 'the strip', 'middle'), l.grid, r.grid, steps(l, ten, { { u, v } }), l.line({ u, v }, DASH), r.line(strip), r.disc(strip[1], 4, true), r.disc(strip[#strip], 4), L.text(155, 109, '3 by 14', 'middle'), b.grid, steps(b, W, { n1, n2 }), b.line(n1, THICK), b.line(n2, THICK) },
  'Above: a closed tour of 3 by 10, and the strip. Its tour goes from the full dot to the ring. Below: the dashed step is out, and two thick steps lead into the strip.')

if only == 'knight-loop' then local bd = board(6, 6, 35, 5, 15); six[#six + 1] = six[1]; local q = {}; for i, s in ipairs(six) do q[i] = { bd.at(s) } end; local d = L.path(q):gsub('^M', 'M')
  local m = assert(io.open('lean/motifs/knight-loop.svg', 'w')); m:write('<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">\n<rect class="ft" x="35" y="5" width="90" height="90"/>\n<path class="sa" d="', d, '"/>\n</svg>\n'); m:close() end
end
