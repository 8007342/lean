-- The pictures of lean/explain/dominoes.md and the small picture lean/motifs/domino-corner.svg. Every covering is checked here with the rules of
-- lean/LeanBoard/Defs/Dominoes.lean, and the small boards are read from lean/LeanBoard/Gomory/Bases.lean. Each picture has a small script
-- dominoes-*.lua that names it. A square is { row, column }, counted from 0. The corner (0, 0) is dark. A domino is { row, column, lying }.
-- A board looks the same in light and in dark mode, so that dark squares stay dark. Its colours are fixed for that reason.
local L = require('ns_lib')
return function(only)
local n, INK, DARK, LIGHT, GRID, BLUE, GOLD = L.n, '#191919', '#a39073', '#f3ebd8', '#757575', '#9cc6f5', '#f2c14e'
local function write(name, ...) if name == only then L.write(name, ...) end end
local function key(r, c) return r * 100 + c end
local function set(list) local s = {}; for _, p in ipairs(list) do s[key(p[1], p[2])] = true end; return s end
local function halves(d) return { d[1], d[2] }, d[3] and { d[1], d[2] + 1 } or { d[1] + 1, d[2] } end
local function isdark(r, c) return (r + c) % 2 == 0 end
-- A board B is { m = rows, n = columns, S = list of missing squares }
local function has(B, r, c) return r >= 0 and c >= 0 and r < B.m and c < B.n and not set(B.S)[key(r, c)] end
local function numbers(B) local d, l = 0, 0; for r = 0, B.m - 1 do for c = 0, B.n - 1 do if has(B, r, c) then if isdark(r, c) then d = d + 1 else l = l + 1 end end end end; return d, l end
local function covers(B, T) local seen, k = {}, 0; for _, d in ipairs(T) do for _, p in ipairs({ halves(d) }) do local i = key(p[1], p[2]); if not has(B, p[1], p[2]) or seen[i] then return false end; seen[i] = true; k = k + 1 end end; local d, l = numbers(B); return k == d + l end
-- A covering, or nil if there is none: each dark square looks for a light partner, and may ask another one to move.
local function cover(B, order) local gone, mate = set(B.S), {}
  local function ok(r, c) return r >= 0 and c >= 0 and r < B.m and c < B.n and not gone[key(r, c)] end
  local function find(r, c, seen) for _, s in ipairs(order or { { 0, 1 }, { 0, -1 }, { 1, 0 }, { -1, 0 } }) do local x, y = r + s[1], c + s[2]; local i = key(x, y); if ok(x, y) and not seen[i] then seen[i] = true; if not mate[i] or find(mate[i][1], mate[i][2], seen) then mate[i] = { r, c }; return true end end end; return false end
  for r = 0, B.m - 1 do for c = 0, B.n - 1 do if ok(r, c) and isdark(r, c) and not find(r, c, {}) then return nil end end end
  local d, l = numbers(B); if d ~= l then return nil end; local T = {}
  for r = 0, B.m - 1 do for c = 0, B.n - 1 do local p = mate[key(r, c)]; if p then T[#T + 1] = { math.min(r, p[1]), math.min(c, p[2]), r == p[1] } end end end; assert(covers(B, T)); return T end

-- Drawing. o.squares: only these rows; o.shift(r): how far a row has moved down
local function box(x, y, w, h, fill, more) return ('<rect x="%s" y="%s" width="%s" height="%s" fill="%s"%s/>'):format(n(x), n(y), n(w), n(h), fill, more or '') end
local function squares(B, x, y, w, move) move = move or function(r) return r end; local a, b, g, m = {}, {}, {}, {}; for r = 0, B.m - 1 do for c = 0, B.n - 1 do local X, Y = n(x + w * c), n(y + w * move(r)); local s = ('M%s %sh%sv%sh-%sz'):format(X, Y, w, w, w)
    if has(B, r, c) then local t = isdark(r, c) and a or b; t[#t + 1] = s else m[#m + 1] = ('M%s %sl%s %sm0 -%sl-%s %s'):format(X, Y, w, w, w, w, w) end; g[#g + 1] = s end end
  return ('<path d="%s" fill="%s"/><path d="%s" fill="%s"/><path d="%s" fill="none" stroke="%s" stroke-width=".8"/>'):format(table.concat(a), DARK, table.concat(b), LIGHT, table.concat(g), GRID) .. (#m > 0 and ('<path d="%s" fill="none" style="stroke:var(--soft);stroke-width:1"/>'):format(table.concat(m)) or '') end
local function tiles(T, x, y, w, fill, move) move = move or function(r) return r end; local t, e = {}, w * .13; for _, d in ipairs(T) do t[#t + 1] = box(x + w * d[2] + e, y + w * move(d[1]) + e, (d[3] and 2 or 1) * w - 2 * e, (d[3] and 1 or 2) * w - 2 * e, 'X', (' rx="%s"'):format(n(w * .2))):gsub(' fill="X"', '') end
  if #t == 0 then return '' end; return ('<g fill="%s" fill-opacity="%s" stroke="%s" stroke-width="%s">%s</g>'):format(fill or '#fff', fill and '.85' or '.28', INK, n(math.min(2, w * .08), 2), table.concat(t)) end
local function word(k) return ({ [0] = 'no', 'one', 'two', 'three', 'four' })[k] or tostring(k) end
local function name(p) return '(' .. p[1] .. ', ' .. p[2] .. ')' end
local function names(S) local t = {}; for i, p in ipairs(S) do t[i] = name(p) end; return #t == 1 and t[1] or table.concat(t, ', ', 1, #t - 1) .. ' and ' .. t[#t] end

-- 1. One dark and one light square under each domino
do local B, T = { m = 4, n = 7, S = {} }, { { 0, 1, true }, { 1, 5, false }, { 2, 1, false }, { 3, 3, true } }; for _, d in ipairs(T) do local p, q = halves(d); assert(has(B, p[1], p[2]) and has(B, q[1], q[2]) and isdark(p[1], p[2]) ~= isdark(q[1], q[2])) end
  write('dominoes-colours', 316, 178, 'A board with 4 rows and 7 columns, coloured dark and light like a chessboard. Four dominoes lie on it, two in rows and two in columns. Each covers one dark and one light square.', { squares(B, 18, 9, 40), tiles(T, 18, 9, 40, BLUE):gsub('%.85', '.55') .. '' }, 'Four dominoes on a board with two colours. Neighbouring squares have different colours. So each domino covers one dark and one light square.') end

-- 2. The famous board
do local B = { m = 8, n = 8, S = { { 0, 0 }, { 7, 7 } } }; local d, l = numbers(B); assert(d == 30 and l == 32 and not cover(B))
  write('dominoes-corners', 316, 226, ('A chessboard of 8 by 8 without two opposite corners. Both of them were dark. %d dark and %d light squares are left.'):format(d, l), { squares(B, 62, 6, 24), L.text(158, 219, d .. ' dark squares, ' .. l .. ' light ones', 'middle') }, ('The chessboard without two opposite corners. A cross marks a missing square. %d dark and %d light squares are left, so dominoes cannot cover them.'):format(d, l)) end

-- 3. Two boards that can be covered
do local A, B = { m = 6, n = 6, S = { { 0, 0 }, { 3, 2 } } }, { m = 5, n = 7, S = { { 0, 2 }, { 2, 3 }, { 3, 5 } } }; local TA, TB = assert(cover(A)), assert(cover(B)); local a, b = numbers(A), numbers(B); assert(#TA == a and #TB == b); local w = 21
  write('dominoes-covered', 316, 170, ('Two boards. On the left 6 by 6 with two missing squares, covered by %d dominoes. On the right 5 by 7 with three missing squares, covered by %d dominoes.'):format(#TA, #TB), { squares(A, 10, 10, w), tiles(TA, 10, 10, w, BLUE), squares(B, 159, 10, w), tiles(TB, 159, 10, w, BLUE), L.text(73, 160, a .. ' dark, ' .. a .. ' light', 'middle'), L.text(232.5, 160, b .. ' dark, ' .. b .. ' light', 'middle') },
  ('Two missing squares on 6 by 6, and three on 5 by 7. The numbers of dark and light squares are equal, and here is a covering for each.')) end

-- 4. Four missing squares and a lonely corner
do local B = { m = 4, n = 6, S = { { 0, 1 }, { 1, 0 }, { 1, 1 }, { 0, 2 } } }; local d, l = numbers(B); assert(d == l and not cover(B)); for _, p in ipairs({ { 0, 1 }, { 1, 0 } }) do assert(not has(B, p[1], p[2])) end; local w = 36
  write('dominoes-four', 316, 186, ('A board of 4 by 6 without the squares %s. The corner (0, 0) is still there, but both its neighbours are missing. %d dark and %d light squares are left.'):format(names(B.S), d, l), { squares(B, 50, 8, w), box(50 + 2, 8 + 2, w - 4, w - 4, 'none', ' style="stroke:#7a0019;stroke-width:4"'), L.text(158, 176, d .. ' dark squares, ' .. l .. ' light ones', 'middle') },
  ('Four missing squares on 4 by 6. %d dark and %d light squares are left. But the corner in the frame has no neighbour any more, so no domino can cover it.'):format(d, l)) end

-- 5. A single row
do local B = { m = 1, n = 4, S = { { 0, 1 }, { 0, 2 } } }; local d, l = numbers(B); assert(d == 1 and l == 1 and not cover(B)); write('dominoes-strip', 316, 62, 'A board with a single row of four squares. The two squares in the middle are missing. One dark square is left at one end, and one light square at the other end.', { squares(B, 78, 8, 40) }, 'A board with one row of four squares, without the two in the middle. One dark and one light square are left, but they are not neighbours.') end

-- 6. Two new rows, step by step, without a script (.turns in site/site.css)
local function group(name, label, S, w, h, caption) if name ~= only then return end; local id, o = name:gsub('dominoes%-', 'domino-'), {}
  local function button(i, t, yes) return yes and ('<label class="btn" for="%s%d">%s</label>'):format(id, i, t) or '<span></span>' end
  for k, s in ipairs(S) do k = k - 1; o[#o + 1] = ('<input type="radio" name="%s" id="%s%d" aria-label="%s"%s><div><svg viewBox="0 0 %d %d" role="img" aria-label="%s">%s</svg><p>%s%s%s</p></div>'):format(id, id, k, L.esc(s.head), k == 0 and ' checked' or '', w, h, L.esc(s.say), s.draw, button(k - 1, 'Back', k > 0), ('<span><b>%s</b><br>%s</span>'):format(s.head, s.line), k < #S - 1 and button(k + 1, 'Next', true) or button(0, 'Again', true)) end
  local f = assert(io.open('lean/figures/' .. name .. '.html', 'w')); f:write('<figure><div class="turns" role="radiogroup" aria-label="', label, '">\n', table.concat(o, '\n'), '\n</div>\n<figcaption>', caption, '</figcaption></figure>\n'); f:close(); print('wrote lean/figures/' .. name .. '.html') end
-- Put two full rows in before row k, or two full columns if `cols`. Gives the new board, its covering, and which dominoes are halves or new.
local function turn(B) local S = {}; for i, p in ipairs(B.S) do S[i] = { p[2], p[1] } end; return { m = B.n, n = B.m, S = S } end
local function turnT(T) local o = {}; for i, d in ipairs(T) do o[i] = { d[2], d[1], not d[3] } end; return o end
local function insert(B, T, k, cols) if cols then local C, a, b, c = insert(turn(B), turnT(T), k); return turn(C), turnT(a), turnT(b), turnT(c) end
  local S, old, half, new, crossed = {}, {}, {}, {}, {}; for i, p in ipairs(B.S) do S[i] = { p[1] < k and p[1] or p[1] + 2, p[2] } end
  for _, d in ipairs(T) do if not d[3] and d[1] == k - 1 then half[#half + 1] = { k - 1, d[2], false }; half[#half + 1] = { k + 1, d[2], false }; crossed[d[2]] = true else old[#old + 1] = { d[1] < k and d[1] or d[1] + 2, d[2], d[3] } end end
  for c = 0, B.n - 1 do if not crossed[c] then new[#new + 1] = { k, c, false } end end; local C, all = { m = B.m + 2, n = B.n, S = S }, {}; for _, t in ipairs({ old, half, new }) do for _, d in ipairs(t) do all[#all + 1] = d end end; assert(covers(C, all)); return C, old, half, new end
do local B, k = { m = 4, n = 6, S = { { 0, 3 }, { 2, 4 } } }, 2
  local T = { { 0, 0, true }, { 0, 2, false }, { 0, 4, true }, { 1, 0, false }, { 1, 1, false }, { 1, 3, true }, { 1, 5, false }, { 2, 2, true }, { 3, 0, true }, { 3, 2, true }, { 3, 4, true } }; assert(covers(B, T)); local C, old, half, new = insert(B, T, k); assert(#half == 6 and #new == 3)
  local w, x, y = 34, 16, 6; local crossing, rest = {}, {}; for _, d in ipairs(T) do if not d[3] and d[1] == k - 1 then crossing[#crossing + 1] = d else rest[#rest + 1] = d end end
  local down = function(r) return r < k and r or r + 2 end; local cut = ('<path d="M%d %dh%d" style="stroke:#7a0019;stroke-width:4"/>'):format(x, y + w * k, w * B.n)
  local open = {}; for _, d in ipairs(crossing) do local X, a, b, e, r = x + w * d[2], y + w * k, y + w * (k + 2), w * .13, w * .2; open[#open + 1] = ('M%s %sV%sq0 -%s %s -%sh%sq%s 0 %s %sV%s'):format(n(X + e), n(a), n(a - w + e + r), n(r), n(r), n(r), n(w - 2 * e - 2 * r), n(r), n(r), n(r), n(a)) .. ('M%s %sV%sq0 %s %s %sh%sq%s 0 %s -%sV%s'):format(n(X + e), n(b), n(b + w - e - r), n(r), n(r), n(r), n(w - 2 * e - 2 * r), n(r), n(r), n(r), n(b)) end
  local gap = { m = 2, n = 6, S = {} }; local some = { m = 2, n = 6, S = {} }; for _, d in ipairs(new) do some.S[#some.S + 1] = { 0, d[2] }; some.S[#some.S + 1] = { 1, d[2] } end
  local function strip(which) local a, b, g = {}, {}, {}; for r = 0, 1 do for c = 0, B.n - 1 do if which[c] then local s = ('M%s %sh%dv%dh-%dz'):format(n(x + w * c), n(y + w * (k + r)), w, w, w); local t = isdark(k + r, c) and a or b; t[#t + 1] = s; g[#g + 1] = s end end end; return ('<path d="%s" fill="%s"/><path d="%s" fill="%s"/><path d="%s" fill="none" stroke="%s" stroke-width=".8"/>'):format(table.concat(a), DARK, table.concat(b), LIGHT, table.concat(g), GRID) end
  local at, others = {}, {}; for _, d in ipairs(crossing) do at[d[2]] = true end; for c = 0, B.n - 1 do others[c] = not at[c] end; local all = {}; for c = 0, B.n - 1 do all[c] = true end
  local base = squares(B, x, y, w, down) .. tiles(rest, x, y, w, nil, down)
  group('dominoes-rows', 'Two new rows are put into a covered board', {
    { head = 'Covered', line = '4 by 6', say = ('A board of 4 by 6 without two squares, covered by %d dominoes. A line marks the cut after row 2. %d dominoes stand across it.'):format(#T, #crossing), draw = squares(B, x, y, w) .. tiles(rest, x, y, w) .. tiles(crossing, x, y, w, GOLD) .. cut },
    { head = 'Pulled apart', line = ('%d are broken'):format(#crossing), say = ('The lower two rows have moved down by two. The %d dominoes across the cut are broken into halves.'):format(#crossing), draw = base .. ('<path d="%s" fill="%s" fill-opacity=".85" stroke="%s" stroke-width="2"/>'):format(table.concat(open), GOLD, INK) },
    { head = 'Halves filled', line = ('%d become %d'):format(#crossing, #half), say = ('In the %d columns with broken dominoes, two new squares fill the gap. Each half now covers one new square too, so there are %d whole dominoes.'):format(#crossing, #half), draw = base .. strip(at) .. tiles(half, x, y, w, GOLD) },
    { head = '6 by 6', line = ('%d new ones'):format(#new), say = ('In each of the other %d columns the two new squares get one new domino. The board of 6 by 6 is covered.'):format(#new), draw = base .. strip(all) .. tiles(half, x, y, w, GOLD) .. tiles(new, x, y, w, BLUE) },
  }, 236, 216, ('Two new rows are put into a covered board. Yellow: the dominoes across the cut, and what becomes of them. Blue: new dominoes in the other columns. In the end all %d squares are covered.'):format(2 * (#rest + #half + #new))) end

-- The 65 small boards, read from the Lean
local bases = {}; do local src = assert(io.open('lean/LeanBoard/Gomory/Bases.lean')):read('a'); src = src:sub(assert(src:find('def baseTilings', 1, true)), assert(src:find('theorem bases_checked', 1, true)))
  for m, k, S, T in src:gmatch('%((%d), (%d), (%b[]), (%b[])%)') do local B, t = { m = tonumber(m), n = tonumber(k), S = {} }, {}; for r, c in S:gmatch('%((%d), (%d)%)') do B.S[#B.S + 1] = { tonumber(r), tonumber(c) } end; for r, c, l in T:gmatch('%((%d), (%d), (%a+)%)') do t[#t + 1] = { tonumber(r), tonumber(c), l == 'true' } end; assert(covers(B, t) and #B.S <= 3); bases[#bases + 1] = { B = B, T = t } end end
assert(#bases == 65)
-- The least picture of a board among all its turned and mirrored copies
local function normal(B) local best; for _, flip in ipairs({ false, true }) do local C = flip and turn(B) or B; if C.m <= C.n then for a = 0, 3 do local t = {}; for i, p in ipairs(C.S) do t[i] = key(a % 2 == 1 and C.m - 1 - p[1] or p[1], a > 1 and C.n - 1 - p[2] or p[2]) end; table.sort(t); local s = C.m .. 'x' .. C.n .. ':' .. table.concat(t, ','); if not best or s < best then best = s end end end end; return best end
local known, sizes = {}, {}; for _, b in ipairs(bases) do local s = normal(b.B); assert(not known[s]); known[s] = b; local z = b.B.m .. ' by ' .. b.B.n; if not sizes[z] then sizes[z] = {}; sizes[#sizes + 1] = z end; table.insert(sizes[z], b) end
-- 7. One of each size
do assert(#sizes == 12); local w, body, x, y, row = 14, {}, 0, 0, 0; local order = {}; for _, z in ipairs(sizes) do local pick = sizes[z][1]; for _, b in ipairs(sizes[z]) do if #b.B.S > #pick.B.S then pick = b end end; order[#order + 1] = { z = z, b = pick, k = #sizes[z] } end
  table.sort(order, function(a, b) local p, q = a.b.B, b.b.B; if p.m ~= q.m then return p.m < q.m end; return p.n < q.n end); local rows, said = { { 1, 2, 3, 4 }, { 5, 6, 7, 8 }, { 9, 10, 11, 12 } }, {}; y = 22
  for _, R in ipairs(rows) do local wide, high = 0, 0; for _, i in ipairs(R) do wide = wide + math.max(order[i].b.B.n * w, 44); high = math.max(high, order[i].b.B.m * w) end; local gapx = (308 - wide) / (#R - 1); x = 4
    for _, i in ipairs(R) do local b = order[i].b; local W = math.max(b.B.n * w, 44); local X = x + (W - b.B.n * w) / 2; body[#body + 1] = squares(b.B, X, y, w) .. tiles(b.T, X, y, w, BLUE) .. L.text(x + W / 2, y - 6, order[i].z, 'middle'); x = x + W + gapx; said[#said + 1] = order[i].k .. ' of ' .. order[i].z end; y = y + high + 30 end
  local shown = 0; for _, o in ipairs(order) do shown = shown + o.k end; assert(shown == 65)
  write('dominoes-small', 316, y - 22, 'One small board of each of the 12 sizes, with its missing squares and a covering. In all there are ' .. table.concat(said, ', ', 1, 11) .. ' and ' .. said[12] .. '.', body, ('Twelve of the %d small boards, one of each size, with the coverings that stand in the Lean file.'):format(#bases)) end

-- 8. The first eight rows are four pairs, and three missing squares spoil at most three of them
do local B = { m = 9, n = 7, S = { { 0, 2 }, { 3, 0 }, { 6, 4 } } }; local used, free = {}, {}; for _, p in ipairs(B.S) do used[p[1] // 2] = true end; for i = 0, 3 do if not used[i] then free[#free + 1] = i end end; assert(#free == 1 and assert(cover(B))); local w, x, y = 22, 30, 6; local b = {}; for i = 0, 3 do local Y = y + 2 * w * i; b[#b + 1] = ('<path d="M%d %dh6v%dh-6" style="fill:none;stroke:var(--ink);stroke-width:1.5"/>'):format(x + B.n * w + 5, Y + 4, 2 * w - 8) .. L.text(x + B.n * w + 17, Y + w + 4.5, used[i] and 'one is missing' or 'full', 'start') end
  write('dominoes-pairs', 316, 210, 'A board with 9 rows and three missing squares. The first eight rows are taken in four pairs. Three pairs have a missing square each, and one pair is full.', { squares(B, x, y, w), box(x + 1.5, y + 2 * w * free[1] + 1.5, B.n * w - 3, 2 * w - 3, 'none', ' style="stroke:#7a0019;stroke-width:4"'), table.concat(b) }, 'The first eight rows are four pairs. Three missing squares can lie in at most three of them. So one pair is full, here the one in the frame.') end

-- 9. From a large board to a small one, and back
do local B0 = { m = 9, n = 9, S = { { 1, 1 }, { 4, 6 }, { 6, 3 } } }; local d, l = numbers(B0); assert(d == l); local way, B = {}, B0
  local function free(C) if C.m < 4 then return nil end; local u = {}; for _, p in ipairs(C.S) do u[p[1]] = true end; for r = C.m - 2, 0, -1 do if not u[r] and not u[r + 1] then return r end end end
  local function drop(C, k) local S = {}; for i, p in ipairs(C.S) do S[i] = { p[1] < k and p[1] or p[1] - 2, p[2] } end; return { m = C.m - 2, n = C.n, S = S } end
  local prefer = false; while true do local a, b = free(B), free(turn(B)); local cols = b and (prefer or not a); local k = cols and b or a; if not k then break end; way[#way + 1] = { B = B, k = k, cols = cols }; B = cols and turn(drop(turn(B), k)) or drop(B, k); prefer = not cols end
  local small = assert(known[normal(B)], 'the last board must be one of the 65'); assert(small); local T = assert(cover(B)); local w, X = 23, 12; local S = {}
  local function draw(C, body) return squares(C, X, 6, w) .. body end; local function band(C, k, cols) return cols and box(X + w * k + 1.5, 7.5, 2 * w - 3, w * C.m - 3, 'none', ' style="stroke:#7a0019;stroke-width:4"') or box(X + 1.5, 6 + w * k + 1.5, w * C.n - 3, 2 * w - 3, 'none', ' style="stroke:#7a0019;stroke-width:4"') end
  local function size(C) return C.m .. ' by ' .. C.n end
  for i, s in ipairs(way) do local what = s.cols and 'columns' or 'rows'; S[#S + 1] = { head = size(s.B), line = '2 full ' .. what, say = ('The board has %s squares, and three are missing. A frame marks two neighbouring %s without a missing square. They will be taken out.'):format(size(s.B), what), draw = draw(s.B, band(s.B, s.k, s.cols)) } end
  S[#S + 1] = { head = size(B), line = 'now it stops', say = ('A board of %s with three missing squares. No two neighbouring rows are full, and no two neighbouring columns.'):format(size(B)), draw = draw(B, '') }
  S[#S + 1] = { head = size(B), line = 'covered', say = ('The board of %s is covered by %d dominoes.'):format(size(B), #T), draw = draw(B, tiles(T, X, 6, w, BLUE)) }
  for i = #way, 1, -1 do local s = way[i]; local C, old, half, new = insert(B, T, s.k, s.cols); assert(normal(C) == normal(s.B)); B = C; T = {}; for _, t in ipairs({ old, half, new }) do for _, q in ipairs(t) do T[#T + 1] = q end end; local what = s.cols and 'columns' or 'rows'
    S[#S + 1] = { head = size(C), line = '2 ' .. what .. ' back', say = ('The two %s are back. The board of %s is covered by %d dominoes.'):format(what, size(C), #T), draw = draw(C, tiles(old, X, 6, w, BLUE) .. tiles(half, X, 6, w, GOLD) .. tiles(new, X, 6, w, GOLD)) } end; assert(covers(B0, T))
  group('dominoes-back', 'From a board of 9 by 9 to a small one, and back', S, 231, 219, ('A board of 9 by 9 without three squares. First two full rows or columns are taken out, again and again. The small board is covered. Then the rows and columns come back. Yellow: the dominoes that are new or have changed.')) end

if only == 'domino-corner' then local B = { m = 4, n = 6, S = { { 0, 0 }, { 2, 3 } } }; local T = assert(cover(B)); local o, w = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }, 20
  for _, d in ipairs(T) do for _, c in ipairs({ 'ft', 'sa' }) do o[#o + 1] = ('<rect class="%s" x="%s" y="%s" width="%s" height="%s" rx="4"/>'):format(c, n(20 + w * d[2] + 1.5), n(10 + w * d[1] + 1.5), (d[3] and 2 or 1) * w - 3, (d[3] and 1 or 2) * w - 3) end end
  o[#o + 1] = '</svg>'; local m = assert(io.open('lean/motifs/domino-corner.svg', 'w')); m:write(table.concat(o, '\n'), '\n'); m:close(); print('wrote lean/motifs/domino-corner.svg') end
end
