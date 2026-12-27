-- The pictures of lean/explain/peg-solitaire.md and the small picture lean/motifs/peg-solitaire-cross.svg. The games are read from
-- lean/LeanBoard/Solitaire/Games.lean and played here with the rules of lean/LeanBoard/Defs/PegSolitaire.lean, jump by jump. Each picture has
-- a small script peg-solitaire-*.lua that names it. A hole is { row, column }, from 0 to 6.
local L = require('ns_lib')
return function(only)
local n = L.n
local function write(name, ...) if name == only then L.write(name, ...) end end
local function key(h) return h[1] * 10 + h[2] end
local function name(h) return '(' .. h[1] .. ', ' .. h[2] .. ')' end
local function mid(i) return i >= 2 and i <= 4 end
local EXTRA = { { 1, 1 }, { 1, 5 }, { 5, 1 }, { 5, 5 } }
local function holes(french) local t = {}; for r = 0, 6 do for c = 0, 6 do local x = mid(r) or mid(c); if french then for _, e in ipairs(EXTRA) do x = x or key(e) == r * 10 + c end end; if x then t[#t + 1] = { r, c } end end end; return t end
local ENGLISH, FRENCH = holes(false), holes(true); assert(#ENGLISH == 33 and #FRENCH == 37)
local function set(B) local s = {}; for _, h in ipairs(B) do s[key(h)] = true end; return s end
local function without(B, h) local s = set(B); s[key(h)] = nil; return s end
local function members(B, s) local t = {}; for _, h in ipairs(B) do if s[key(h)] then t[#t + 1] = h end end; return t end

-- One jump by the rules: from a over b to c. Gives the new set of pegs, or an error.
local function jump(on, P, a, c)
  local dr, dc = c[1] - a[1], c[2] - a[2]; assert((dr == 0 and math.abs(dc) == 2) or (dc == 0 and math.abs(dr) == 2), 'in a line, two holes on')
  local b = { a[1] + dr // 2, a[2] + dc // 2 }; assert(on[key(a)] and on[key(b)] and on[key(c)] and P[key(a)] and P[key(b)] and not P[key(c)], 'the rules')
  local Q = {}; for k in pairs(P) do Q[k] = true end; Q[key(a)], Q[key(b)], Q[key(c)] = nil, nil, true; return Q, b end
local source = assert(io.open('lean/LeanBoard/Solitaire/Games.lean')):read('a')
local function games(def) local s = source:sub((assert(source:find('def ' .. def .. ' :', 1, true)))); s = s:sub(1, (s:find('\n\n', 1, true))); local t = {}
  for r, c, x, y, l in s:gmatch('%(%((%d), (%d)%), %((%d), (%d)%),%s*%[([%d,%s]*)%]%)') do local g = { s = { tonumber(r), tonumber(c) }, q = { tonumber(x), tonumber(y) }, jumps = {} }
    for a, b, d, e in l:gmatch('(%d)(%d)(%d)(%d)') do g.jumps[#g.jumps + 1] = { { tonumber(a), tonumber(b) }, { tonumber(d), tonumber(e) } } end; t[#t + 1] = g end; return t end
local function play(B, g) local on, P = set(B), without(B, g.s); local out = { P }; for i, j in ipairs(g.jumps) do local Q, b = jump(on, P, j[1], j[2]); j.over = b; out[i + 1] = Q; P = Q end; local last = members(B, P); assert(#last == 1 and key(last[1]) == key(g.q), 'one peg, in the right hole'); return out end
local E, F = games('englishGames'), games('frenchGames'); assert(#E == 21 and #F == 10)
local GAME; for _, g in ipairs(E) do assert(#g.jumps == 31); play(ENGLISH, g); if key(g.s) == 33 and key(g.q) == 33 then GAME = g end end
for _, g in ipairs(F) do assert(#g.jumps == 35); play(FRENCH, g) end; assert(GAME)

-- The answers of the theorem, for a first empty hole s and a last peg q
local function englishEnd(s, q) return s[1] % 3 == q[1] % 3 and s[2] % 3 == q[2] % 3 end
local function start(s) return (s[1] % 3 == 0) ~= (s[2] % 3 == 0) end
local function frenchEnd(s, q) return start(s) and (s[1] + q[1]) % 3 == 0 and (s[2] + q[2]) % 3 == 0 end
-- The colour of a hole: k = 1 for one direction of the diagonals, k = 2 for the other
local function colour(k, h) return (h[1] + k * h[2]) % 3 end
local function counts(k, B, P) local t = { 0, 0, 0 }; for _, h in ipairs(members(B, P)) do local i = colour(k, h) + 1; t[i] = t[i] + 1 end; return t end
for k = 1, 2 do assert(table.concat(counts(k, ENGLISH, without(ENGLISH, { 3, 3 })), ' ') == '10 11 11'); assert(table.concat(counts(k, FRENCH, without(FRENCH, { 3, 3 })), ' ') == '12 12 12') end

-- A board with its corner at (x, y) and holes w apart
local function board(B, x, y, w) local b = {}
  local function X(h) return x + w * (h[2] + .5) end; local function Y(h) return y + w * (h[1] + .5) end; b.X, b.Y = X, Y
  local function dots(list, d, colour) if #list == 0 then return '' end; local p = {}; for i, h in ipairs(list) do p[i] = 'M' .. n(X(h)) .. ' ' .. n(Y(h)) .. 'h0' end; return ('<path d="%s" style="fill:none;stroke:%s;stroke-width:%s;stroke-linecap:round"/>'):format(table.concat(p), colour, n(d)) end
  b.holes = dots(B, w * .84, 'var(--line)') .. dots(B, w * .84 - 2, 'var(--bg)')
  function b.pegs(list) return dots(list, w * .56, 'var(--ink)') end
  function b.ring(h, dash) return ('<circle cx="%s" cy="%s" r="%s" style="fill:none;stroke:var(--ink);stroke-width:%s"/>'):format(n(X(h)), n(Y(h)), n(w * .42), dash and '1.4;stroke-dasharray:3 3' or '2.4') end
  function b.cross(h) local a, k = { X(h), Y(h) }, w * .2; return ('<path d="M%s %sl%s %sm0 %sl%s %s" style="fill:none;stroke:var(--ink);stroke-width:2"/>'):format(n(a[1] - k), n(a[2] - k), n(2 * k), n(2 * k), n(-2 * k), n(-2 * k), n(2 * k)) end
  function b.arrow(a, c) local dx, dy = (X(c) - X(a)), (Y(c) - Y(a)); local l = math.sqrt(dx * dx + dy * dy); dx, dy = dx / l, dy / l; local px, py, e = X(c) - dx * w * .48, Y(c) - dy * w * .48, w * .3
    local s = { X(a) + dx * w * .1, Y(a) + dy * w * .1 }; return ('<path d="M%s %sL%s %s%s" style="fill:none;stroke:var(--ink);stroke-width:1.8"/>'):format(n(s[1]), n(s[2]), n(px), n(py), L.head(px, py, dx, dy, w * .24)) end
  function b.colours(k, but) local t = {}; for _, h in ipairs(B) do if key(h) ~= key(but or { 9, 9 }) then local i = colour(k, h); t[#t + 1] = ('<circle cx="%s" cy="%s" r="%s" class="s%d"/>'):format(n(X(h)), n(Y(h)), n(w * .44), i + 1) .. L.text(X(h), Y(h) + 4.5, tostring(i), 'middle') end end; return table.concat(t) end
  function b.numbers() local t = {}; for i = 0, 6 do t[#t + 1] = L.text(x + w * (i + .5), y - 4, tostring(i), 'middle'); t[#t + 1] = L.text(x - 5, y + w * (i + .5) + 4.5, tostring(i), 'end') end; return table.concat(t) end
  return b end
local function dash(x, y, X, Y) return ('<path d="M%s %sL%s %s" style="fill:none;stroke:var(--ink);stroke-width:1.2;stroke-dasharray:4 4"/>'):format(n(x), n(y), n(X), n(Y)) end
local function names(list) local t = {}; for i, h in ipairs(list) do t[i] = name(h) end; return #t == 1 and t[1] or table.concat(t, ', ', 1, #t - 1) .. ' and ' .. t[#t] end
local M, l, r = { 3, 3 }

l, r = board(ENGLISH, 14, 40, 20), board(FRENCH, 170, 40, 20); local marks = {}; for _, h in ipairs(EXTRA) do marks[#marks + 1] = r.ring(h) end
write('peg-solitaire-boards', 316, 186, 'Two boards. Left, the English board, a cross of 33 holes. Right, the French board with four more holes: ' .. names(EXTRA) .. '. Each hole has a peg, and only the middle hole (3, 3) is empty. The rows and columns are numbered from 0 to 6.',
  { L.text(84, 14, 'English: 33 holes', 'middle'), L.text(240, 14, 'French: 37 holes', 'middle'), l.holes, l.pegs(members(ENGLISH, without(ENGLISH, M))), l.numbers(), r.holes, r.pegs(members(FRENCH, without(FRENCH, M))), table.concat(marks), r.numbers() },
  'The start with the middle hole empty. The thick rings mark the four holes that only the French board has. The numbers count rows and columns from 0.')

-- One jump, in the third row of the English board
local P0 = without(ENGLISH, M); local a, c = { 3, 1 }, { 3, 3 }; local P1, b1 = jump(set(ENGLISH), P0, a, c)
l, r = board(ENGLISH, 6, 24, 20), board(ENGLISH, 170, 24, 20)
write('peg-solitaire-jump', 316, 170, 'The English board, twice. Before the jump only the middle is empty, and there are 32 pegs. An arrow leads from ' .. name(a) .. ' to ' .. name(c) .. '. After it the peg stands in ' .. name(c) .. '. The holes ' .. name(a) .. ' and ' .. name(b1) .. ' are empty, and 31 pegs are left.',
  { L.text(76, 14, #members(ENGLISH, P0) .. ' pegs', 'middle'), L.text(240, 14, #members(ENGLISH, P1) .. ' pegs', 'middle'), l.holes, l.pegs(members(ENGLISH, P0)), ('<path d="M%s %sQ%s %s %s %s%s" style="fill:none;stroke:var(--ink);stroke-width:2"/>'):format(n(l.X(a)), n(l.Y(a) - 7), n(l.X(b1)), n(l.Y(b1) - 27), n(l.X(c)), n(l.Y(c) - 3), L.head(l.X(c), l.Y(c) - 3, 1, 1.6, 6)), r.holes, r.pegs(members(ENGLISH, P1)), r.ring(a, true), r.cross(b1), r.ring(c) },
  ('One jump. The peg from %s has gone over the peg in %s and now stands in %s, in the thick ring. The peg it jumped over is taken away: see the cross.'):format(name(a), name(b1), name(c)))

l, r = board(ENGLISH, 8, 28, 21), board(FRENCH, 163, 28, 21)
write('peg-solitaire-colours', 318, 206, 'The two boards with a number in each hole but the middle one: 0, 1 or 2 for the three colours. The colours follow one another along each row and each column. English board: 10 pegs with the colour 0, 11 with 1, and 11 with 2. French board: 12 pegs of each colour.',
  { L.text(81, 14, 'English', 'middle'), L.text(236, 14, 'French', 'middle'), l.holes, l.colours(1, M), r.holes, r.colours(1, M), L.text(81, 196, '10, 11 and 11 pegs', 'middle'), L.text(236, 196, '12, 12 and 12 pegs', 'middle') },
  'The numbers 0, 1 and 2 stand for the three colours. Three holes next to each other in a line always have three different ones. Below: how many pegs have the colours 0, 1 and 2.')

-- The numbers of pegs with each colour during the written game, and even or odd
if only == 'peg-solitaire-counts' then local out, body, x, y, said = play(ENGLISH, GAME), {}, { 40, 118, 184, 250 }, 34, {}
  body[#body + 1] = L.text(x[1], 16, 'after jump', 'middle'); for i = 0, 2 do body[#body + 1] = L.text(x[i + 2], 16, 'colour ' .. i, 'middle') end
  local shown = { 0, 1, 2, 3, -1, 30, 31 }; for j, k in ipairs(shown) do local yy = y + 22 * (j - 1); if k < 0 then for i = 1, 4 do body[#body + 1] = L.text(x[i], yy + 4, '…', 'middle') end
    else local t = counts(1, ENGLISH, out[k + 1]); body[#body + 1] = L.text(x[1], yy + 4, k == 0 and 'start' or tostring(k), 'middle'); for i = 1, 3 do local odd = t[i] % 2 == 1; body[#body + 1] = ('<rect x="%d" y="%s" width="50" height="18" rx="4" style="fill:var(--%s);stroke:var(--ink);stroke-width:%s"/>'):format(x[i + 1] - 25, n(yy - 9.5), odd and 'wash' or 'bg', odd and '1.8' or '.6') .. L.text(x[i + 1], yy + 4.5, tostring(t[i]), 'middle') end; said[#said + 1] = (k == 0 and 'at the start' or 'after jump ' .. k) .. ' ' .. table.concat(t, ', ') end end
  for i, P in ipairs(out) do local t = counts(1, ENGLISH, P); assert(t[2] % 2 == t[3] % 2 and t[1] % 2 ~= t[2] % 2, i) end
  write('peg-solitaire-counts', 300, 180, 'A table: how many pegs have the colours 0, 1 and 2 in the game above, ' .. table.concat(said, '; ') .. '. The numbers for the colours 1 and 2 are always both even or both odd, and the number for the colour 0 is the other way round.', body,
    'The pegs of each colour in the game above. A thick frame: an odd number. Each jump changes all three from even to odd, or from odd to even. So the colours 1 and 2 stay alike, and the colour 0 stays different.') end

-- The colour 0 in both directions
local one, two, both = {}, {}, {}; for _, h in ipairs(ENGLISH) do local p, q = colour(1, h) == 0, colour(2, h) == 0; if p then one[#one + 1] = h end; if q then two[#two + 1] = h end; if p and q then both[#both + 1] = h; assert(englishEnd(M, h)) else assert(not englishEnd(M, h)) end end; assert(#both == 5 and #one == 11 and #two == 11)
local t = {}; for i, x in ipairs({ { one, 'one direction' }, { two, 'the other' }, { both, 'both times' } }) do local B = board(ENGLISH, 2 + 107 * (i - 1), 24, 14); t[#t + 1] = L.text(51 + 107 * (i - 1), 14, x[2], 'middle') .. B.holes .. B.pegs(x[1]) end
write('peg-solitaire-five', 318, 126, 'The English board, three times. First the eleven holes with the colour 0 along one direction of the diagonals. Then the eleven for the other direction. Last the five holes that have it both times: ' .. names(both) .. '.', t,
  'Left and middle: the holes with the colour 0, for the two directions of the diagonals. Right: the five holes that have it both times. Only there can the last peg stand.')

local function ends(B, f, s) local o = {}; for _, q in ipairs(B) do if f(s, q) then o[#o + 1] = q end end; return o end
local s1, s2 = { 0, 2 }, { 2, 2 }; local e1, e2 = ends(ENGLISH, englishEnd, s1), ends(ENGLISH, englishEnd, s2); l, r = board(ENGLISH, 14, 40, 20), board(ENGLISH, 170, 40, 20)
write('peg-solitaire-english', 316, 186, 'The English board, twice. Left, the hole ' .. name(s1) .. ' is empty at the start, and the last peg can stand in ' .. names(e1) .. '. Right, the hole ' .. name(s2) .. ' is empty at the start, and the last peg can stand in ' .. names(e2) .. '.',
  { L.text(84, 14, name(s1) .. ' empty', 'middle'), L.text(240, 14, name(s2) .. ' empty', 'middle'), l.holes, l.pegs(e1), l.ring(s1), l.numbers(), r.holes, r.pegs(e2), r.ring(s2), r.numbers() },
  'The thick ring is the hole that is empty at the start. The dots are the holes where the last peg can stand. From one to the other the row changes by 0, 3 or 6, and so does the column.')

local good = {}; for _, h in ipairs(FRENCH) do if start(h) then good[#good + 1] = h end end; assert(#good == 16); l = board(FRENCH, 74, 22, 26)
write('peg-solitaire-sixteen', 316, 210, 'The French board with 16 marked holes: ' .. names(good) .. '.', { l.holes, l.pegs(good), l.numbers() },
  'The French board. The 16 dots are the first empty holes that work. For each of them, one of the two numbers is 0, 3 or 6, and the other is not.')

s1, s2 = { 0, 4 }, { 2, 3 }; e1, e2 = ends(FRENCH, frenchEnd, s1), ends(FRENCH, frenchEnd, s2); l, r = board(FRENCH, 14, 40, 20), board(FRENCH, 170, 40, 20)
for _, s in ipairs(good) do assert(not frenchEnd(s, s) and #ends(FRENCH, frenchEnd, s) > 0) end
write('peg-solitaire-french', 316, 186, 'The French board, twice. Left, the hole ' .. name(s1) .. ' is empty at the start, and the last peg can stand in ' .. names(e1) .. '. Right, the hole ' .. name(s2) .. ' is empty at the start, and the last peg can stand in ' .. names(e2) .. '.',
  { L.text(84, 14, name(s1) .. ' empty', 'middle'), L.text(240, 14, name(s2) .. ' empty', 'middle'), l.holes, l.pegs(e1), l.ring(s1), l.numbers(), r.holes, r.pegs(e2), r.ring(s2), r.numbers() },
  'The thick ring is the hole that is empty at the start. The dots are the holes where the last peg can stand. On this board it never stands in the first empty hole.')

-- The whole game with Back and Next, without a script: one radio button for each board (.turns in site/site.css). The arrow keys work too.
if only == 'peg-solitaire-game' then local out, o, last = play(ENGLISH, GAME), {}, #GAME.jumps; local B = board(ENGLISH, 6, 6, 32)
  local function button(i, s, on) return on and ('<label class="btn" for="pegs%d">%s</label>'):format(i, s) or '<span></span>' end
  for i, P in ipairs(out) do local k = i - 1; local j, p = GAME.jumps[k], members(ENGLISH, P); local body, said, head
    if j then local rest = {}; for _, h in ipairs(p) do if key(h) ~= key(j[2]) then rest[#rest + 1] = h end end; assert(#p == 32 - k)
      body = B.pegs(rest) .. B.pegs({ j[2] }) .. B.ring(j[2]) .. B.ring(j[1], true) .. B.cross(j.over); head = ('Jump %d of %d'):format(k, last)
      said = ('Jump %d of %d: from %s over %s to %s. %d %s left.'):format(k, last, name(j[1]), name(j.over), name(j[2]), #p, #p == 1 and 'peg is' or 'pegs are')
    else body, head, said = B.pegs(p), 'The start', 'The start: 32 pegs, and the middle hole (3, 3) is empty.' end
    o[#o + 1] = ('<input type="radio" name="pegs" id="pegs%d" aria-label="%s"%s><div><svg viewBox="0 0 236 236" role="img" aria-label="%s">%s</svg><p>%s%s%s</p></div>'):format(k, head, k == 0 and ' checked' or '', said, B.holes .. body,
      button(k - 1, 'Back', k > 0), ('<span><b>%s</b><br>%d %s</span>'):format(head, #p, #p == 1 and 'peg' or 'pegs'), k < last and button(k + 1, 'Next', true) or button(0, 'Again', true)) end
  local f = assert(io.open('lean/figures/peg-solitaire-game.html', 'w')); f:write('<figure><div class="turns" role="radiogroup" aria-label="A whole game, board by board">\n', table.concat(o, '\n'), '\n</div>\n<figcaption>A whole game with ', last, ' jumps. Press Next to see the next jump. The thick ring is the peg that has just landed. The dashed ring is where it came from, and the cross is the peg that was taken away.</figcaption></figure>\n'); f:close(); print('wrote lean/figures/peg-solitaire-game.html') end

if only == 'peg-solitaire-cross' then local o, w = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }, 13.4; for _, h in ipairs(ENGLISH) do local x, y, m = 80 + w * (h[2] - 3), 50 + w * (h[1] - 3), key(h) == 33; o[#o + 1] = ('<circle class="%s" cx="%s" cy="%s" r="%s"/>'):format(m and 'sa' or 'ft', n(x), n(y), m and '4.6' or '4.4') end
  o[#o + 1] = '</svg>'; local m = assert(io.open('lean/motifs/peg-solitaire-cross.svg', 'w')); m:write(table.concat(o, '\n'), '\n'); m:close() end
end
