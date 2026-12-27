-- The pictures of lean/explain/lights-out.md and the small picture lean/motifs/lamp-cross.svg. The patterns are read from
-- lean/LeanBoard/Defs/LightsOut.lean and the positions are played here with its rule for one press. Each picture has a small script
-- lights-out-*.lua that names it. A lamp of a board is { row, column }, counted from 0.
local L = require('ns_lib')
return function(only)
local n = L.n
local function write(name, ...) if name == only then L.write(name, ...) end end
local function key(p) return p[1] * 10 + p[2] end
local function name(p) return '(' .. p[1] .. ', ' .. p[2] .. ')' end
local function lamps(m) local t = {}; for r = 0, m - 1 do for c = 0, m - 1 do t[#t + 1] = { r, c } end end; return t end
local function near(p, q) return math.abs(p[1] - q[1]) + math.abs(p[2] - q[2]) <= 1 end
local function count(s) local k = 0; for _ in pairs(s) do k = k + 1 end; return k end
local function press(m, b, v) local out = {}; for _, w in ipairs(lamps(m)) do local lit = b[key(w)] == true; if near(v, w) then lit = not lit end; out[key(w)] = lit or nil end; return out end
local function play(m, b, l) for _, v in ipairs(l) do b = press(m, b, v) end; return b end
local function all(m) local s = {}; for _, p in ipairs(lamps(m)) do s[key(p)] = true end; return s end
local function same(a, b) for k in pairs(a) do if not b[k] then return false end end; return count(a) == count(b) end

-- The patterns, as they are drawn in the Lean file
local source = assert(io.open('lean/LeanBoard/Defs/LightsOut.lean')):read('a')
local function patterns(m) local out = {}; local from = assert(source:find('def patterns' .. m, 1, true)); local part = source:sub(from, (source:find('\n\n', from, true)))
  for text in part:gmatch('drawn ' .. m .. ' (%[%b[].-%]%])') do local s, i = { cells = {} }, 0; for d in text:gmatch('[01]') do local p = { i // m, i % m }; if d == '1' then s[key(p)] = true; s.cells[#s.cells + 1] = p end; i = i + 1 end; assert(i == m * m); out[#out + 1] = s end; return out end
local FOUR, FIVE = patterns(4), patterns(5); assert(#FOUR == 4 and #FIVE == 2)
local function flips(m, list, w) local k = 0; for _, v in ipairs(list) do if near(v, w) then k = k + 1 end end; return k end
for m, P in pairs({ [4] = FOUR, [5] = FIVE }) do for _, q in ipairs(P) do for _, w in ipairs(lamps(m)) do assert(flips(m, q.cells, w) % 2 == 0, 'quiet') end end end
local function lit(b, q) local k = 0; for _, p in ipairs(q.cells) do if b[key(p)] then k = k + 1 end end; return k end
local function even(b, P) for _, q in ipairs(P) do if lit(b, q) % 2 == 1 then return false end end; return true end

-- The shortest way to switch off a position: the first row of presses decides all others.
local function solve(m, b) local best
  for mask = 0, 2 ^ m - 1 do local at, l = b, {}; for c = 0, m - 1 do if mask >> c & 1 == 1 then l[#l + 1] = { 0, c }; at = press(m, at, { 0, c }) end end
    for r = 1, m - 1 do for c = 0, m - 1 do if at[key({ r - 1, c })] then l[#l + 1] = { r, c }; at = press(m, at, { r, c }) end end end
    if count(at) == 0 and (not best or #l < #best) then best = l end end; return best end
-- The rule of the theorem and the play agree, for every position that the picture uses and for every single lamp.
for _, p in ipairs(lamps(5)) do local b = { [key(p)] = true }; assert((solve(5, b) ~= nil) == even(b, FIVE)) end
for _, p in ipairs(lamps(4)) do local b = { [key(p)] = true }; assert((solve(4, b) ~= nil) == even(b, FOUR)) end

-- Many lamps with the room w, each { x, y, lit }, in a few paths so that the page stays small. A lit one has rays, a dark one is an empty ring.
local function shine(list, w) local on, off, rays = {}, {}, {}
  for _, l in ipairs(list) do local t = l[3] and on or off; t[#t + 1] = ('M%s %sh0'):format(n(l[1]), n(l[2])); if l[3] then for i = 0, 3 do local a = i * math.pi / 4; local x, y = math.cos(a) * w * .43, math.sin(a) * w * .43; rays[#rays + 1] = ('M%s %sl%s %s'):format(n(l[1] - x), n(l[2] - y), n(2 * x), n(2 * y)) end end end
  local function dots(t, d, colour) return #t == 0 and '' or ('<path d="%s" style="fill:none;stroke:%s;stroke-width:%s;stroke-linecap:round"/>'):format(table.concat(t), colour, n(d)) end
  return dots(off, w * .5 + 1, 'var(--soft)') .. dots(off, w * .5 - 1, 'var(--bg)') .. (#rays > 0 and ('<path d="%s" style="stroke:var(--ink);stroke-width:%s"/>'):format(table.concat(rays), n(w * .05 + .3)) or '') .. dots(on, w * .5 + 4, 'var(--bg)') .. dots(on, w * .5 + 1.4, 'var(--ink)') .. dots(on, w * .5 - 1, 'var(--k2)') end
local function board(m, x, y, w) local b = {}
  function b.at(p) return x + w * (p[2] + .5), y + w * (p[1] + .5) end
  function b.lamps(s) local t = {}; for _, p in ipairs(lamps(m)) do local X, Y = b.at(p); t[#t + 1] = { X, Y, s[key(p)] } end; return shine(t, w) end
  function b.frame(list, dash) local t = {}; for _, p in ipairs(list) do t[#t + 1] = ('<rect x="%s" y="%s" width="%s" height="%s" rx="3" style="fill:none;stroke:var(--ink);stroke-width:%s"/>'):format(n(x + w * p[2] + 1), n(y + w * p[1] + 1), n(w - 2), n(w - 2), dash and '1.2;stroke-dasharray:3 3' or '2') end; return table.concat(t) end
  function b.area(q) local t = {}; for _, p in ipairs(q.cells) do t[#t + 1] = ('<rect class="s1" x="%s" y="%s" width="%s" height="%s"/>'):format(n(x + w * p[2]), n(y + w * p[1]), n(w), n(w)) end; return table.concat(t) end
  function b.grid() local t = {}; for i = 0, m do t[#t + 1] = ('M%s %sh%sM%s %sv%s'):format(n(x), n(y + w * i), n(m * w), n(x + w * i), n(y), n(m * w)) end; return '<path d="' .. table.concat(t) .. '" style="fill:none;stroke:var(--soft);stroke-width:.6"/>' end
  return b end
local function names(list) local t = {}; for i, h in ipairs(list) do t[i] = name(h) end; return #t == 1 and t[1] or table.concat(t, ', ', 1, #t - 1) .. ' and ' .. t[#t] end

local body, at = {}, { { 0, 0 }, { 0, 2 }, { 2, 2 } }; local size = {}
for i, p in ipairs(at) do local b, s = board(5, 4 + 106 * (i - 1), 22, 19), press(5, {}, p); size[i] = count(s); body[#body + 1] = L.text(51.5 + 106 * (i - 1), 14, size[i] .. ' lamps change', 'middle') .. b.lamps(s) .. b.frame({ p }) end
assert(size[1] == 3 and size[2] == 4 and size[3] == 5)
write('lights-out-press', 316, 122, 'Three boards with 5 rows of 5 lamps. All lamps were dark, and one lamp was pressed. In the corner ' .. name(at[1]) .. ' three lamps are lit now, at the edge ' .. name(at[2]) .. ' four, and in the middle ' .. name(at[3]) .. ' five.', body, 'All lamps were dark, and then the lamp in the frame was pressed. A lamp with rays is lit. In the corner 3 lamps change, at the edge 4, and further inside 5.')

local A, B = { 1, 1 }, { 2, 2 }; local ways = { { 'A, then B', { A, B } }, { 'B, then A', { B, A } }, { 'A, B, then A', { A, B, A } } }; body = {}; local after = {}
for i, w in ipairs(ways) do local x = 8 + 106 * (i - 1); local b = board(4, x, 22, 22); after[i] = play(4, {}, w[2]); body[#body + 1] = L.text(x + 44, 14, w[1], 'middle') .. b.lamps(after[i]) .. b.frame({ A, B }) end
assert(same(after[1], after[2]) and same(after[3], press(4, {}, B)))
write('lights-out-order', 316, 116, 'Three boards with 4 rows of 4 lamps, all dark at the start. The lamp A is ' .. name(A) .. ' and the lamp B is ' .. name(B) .. '. Pressing A and then B gives the same position as B and then A. Pressing A, B and A again gives the position after B alone.', body, 'Three ways to press the two lamps in frames, on a dark board. A is the upper one and B is the lower one. The first two end alike. On the right A is pressed twice, and only B counts.')

local nine = solve(3, all(3)); assert(#nine == 5); body = {}; local s = all(3)
for i = 0, 5 do local x, y = 10 + 106 * (i % 3), 22 + 108 * (i // 3); if i > 0 then s = press(3, s, nine[i]) end; local b = board(3, x, y, 26); body[#body + 1] = L.text(x + 39, y - 8, i == 0 and 'start' or 'press ' .. i, 'middle') .. b.lamps(s) .. (i > 0 and b.frame({ nine[i] }) or '') end; assert(count(s) == 0)
write('lights-out-nine', 316, 212, 'Six boards with 3 rows of 3 lamps. At the start all are lit. Then ' .. names(nine) .. ' are pressed, one after the other. In the end all lamps are dark.', body, 'The board with 3 rows, all lit. Press the four corners and the middle. The frame shows the lamp that was just pressed. After five presses all lamps are dark.')

-- A graph that is not a board
local P, E = { { 40, 38 }, { 118, 22 }, { 196, 52 }, { 140, 118 }, { 46, 112 }, { 276, 34 }, { 262, 116 } }, { { 1, 2 }, { 2, 3 }, { 3, 4 }, { 4, 5 }, { 5, 1 }, { 2, 4 }, { 3, 6 }, { 3, 7 } }; local adj = {}
for i = 1, #P do adj[i] = { [i] = true } end; for _, e in ipairs(E) do adj[e[1]][e[2]], adj[e[2]][e[1]] = true, true end
local best, times; for mask = 0, 2 ^ #P - 1 do local set, k = {}, 0; for i = 1, #P do if mask >> (i - 1) & 1 == 1 then set[i] = true; k = k + 1 end end; local t, ok = {}, true
  for i = 1, #P do t[i] = 0; for j in pairs(set) do if adj[i][j] then t[i] = t[i] + 1 end end; ok = ok and t[i] % 2 == 1 end; if ok and (not best or k < best.k) then best, times = { set = set, k = k }, t end end; assert(best)
body = {}; for _, e in ipairs(E) do body[#body + 1] = ('<path d="M%d %dL%d %d" style="stroke:var(--soft);stroke-width:1.4"/>'):format(P[e[1]][1], P[e[1]][2], P[e[2]][1], P[e[2]][2]) end
for i, p in ipairs(P) do body[#body + 1] = ('<circle cx="%d" cy="%d" r="15" style="fill:var(--bg);stroke:var(--ink);stroke-width:%s"/>'):format(p[1], p[2], best.set[i] and '3.2' or '1') .. L.text(p[1], p[2] + 4.5, tostring(times[i]), 'middle') end
write('lights-out-graph', 316, 140, #P .. ' lamps, joined by ' .. #E .. ' lines. ' .. best.k .. ' of them have a thick ring: they are pressed. The number in each lamp says how often it changes. All numbers are odd.', body, 'Seven lamps, all lit at the start. Lines join neighbours. Press the ' .. best.k .. ' lamps with a thick ring. The number says how often a lamp changes. It is always odd, so every lamp goes out.')

for m, P in pairs({ [4] = FOUR, [5] = FIVE }) do body = {}; local w, gap = m == 4 and 18 or 24, m == 4 and 80 or 156; local left, kinds = m == 4 and 2 or 20, {}
  for i, q in ipairs(P) do local x = left + gap * (i - 1); local b = board(m, x, 22, w); body[#body + 1] = L.text(x + m * w / 2, 14, #q.cells .. ' lamps', 'middle') .. b.area(q) .. b.grid(); for _, p in ipairs(lamps(m)) do local X, Y = b.at(p); local k = flips(m, q.cells, p); kinds[k] = true; body[#body + 1] = L.text(X, Y + 4.5, tostring(k), 'middle') end end
  for k in pairs(kinds) do assert(k % 2 == 0) end
  write('lights-out-quiet' .. m, 316, 24 + m * w + 4, #P .. ' boards with ' .. m .. ' rows of ' .. m .. ' lamps. On each one a set of lamps is shaded: ' .. (m == 4 and '8 lamps each.' or '16 lamps and 12 lamps.') .. ' The number in each place says how often that lamp changes if one presses all shaded lamps. All numbers are even.', body,
    (m == 4 and 'The four sets for the board with 4 rows, shaded.' or 'The two sets for the board with 5 rows, shaded.') .. ' Press all lamps of one set. The number says how often each lamp changes. All numbers are even, so nothing has changed in the end.') end

local works, fails = play(5, {}, { { 1, 1 }, { 3, 4 }, { 0, 3 } }), nil; fails = {}; for k in pairs(works) do fails[k] = true end; fails[key({ 0, 1 })] = not fails[key({ 0, 1 })] or nil; assert(even(works, FIVE) and solve(5, works) and not even(fails, FIVE) and not solve(5, fails)); body = {}
for i, b in ipairs({ works, fails }) do for j, q in ipairs(FIVE) do local x, y = 36 + 146 * (j - 1), 22 + 152 * (i - 1); local g, k = board(5, x, y, 20), lit(b, q); body[#body + 1] = (j == 1 and L.text(x + 123, y - 8, i == 1 and 'can be switched off' or 'cannot be switched off', 'middle') or '') .. g.area(q) .. g.lamps(b) .. L.text(x + 50, y + 116, k .. ' in the set: ' .. (k % 2 == 0 and 'even' or 'odd'), 'middle') end end
write('lights-out-decide', 316, 296, 'Two positions on the board with 5 rows, each drawn twice, once with each of the two sets shaded. In the upper one, ' .. lit(works, FIVE[1]) .. ' and ' .. lit(works, FIVE[2]) .. ' lit lamps are in the sets, so it can be switched off. In the lower one the lamp (0, 1) is different, the numbers are ' .. lit(fails, FIVE[1]) .. ' and ' .. lit(fails, FIVE[2]) .. ', and it cannot.', body,
  'Two positions, each with both sets. Count the lit lamps in the shaded part. Above, both numbers are even, so it works. Below, one lamp is different: (0, 1). One number is odd, so it does not work.')

-- Where a press touches a set
local q = FIVE[1]; local tries = { { 0, 0 }, { 2, 2 }, { 0, 2 } }; body = {}; local hits = {}
for i, p in ipairs(tries) do local x = 4 + 106 * (i - 1); local b = board(5, x, 22, 19); local list = {}; for _, w in ipairs(lamps(5)) do if near(p, w) then list[#list + 1] = w end end; local k = 0; for _, w in ipairs(list) do if q[key(w)] then k = k + 1 end end; hits[i] = k; assert(k % 2 == 0)
  local rings = {}; for _, w in ipairs(list) do local X, Y = b.at(w); rings[#rings + 1] = ('<circle cx="%s" cy="%s" r="5" style="fill:%s;stroke:var(--ink);stroke-width:1.3"/>'):format(n(X), n(Y), q[key(w)] and 'var(--ink)' or 'var(--bg)') end
  body[#body + 1] = L.text(x + 47.5, 14, k .. ' in the set', 'middle') .. b.area(q) .. b.grid() .. table.concat(rings) .. b.frame({ p }) end
write('lights-out-why', 316, 122, 'The first set for 5 rows, three times. A press on ' .. name(tries[1]) .. ' changes ' .. hits[1] .. ' lamps of the set, one on ' .. name(tries[2]) .. ' changes ' .. hits[2] .. ', and one on ' .. name(tries[3]) .. ' changes ' .. hits[3] .. '.', body, 'The first set for 5 rows, and three presses. Circles mark the lamps that change. The full circles are in the set, and their number is always even.')

local one = {}; for _, p in ipairs(lamps(5)) do if even({ [key(p)] = true }, FIVE) then one[#one + 1] = p end end; local none = 0; for _, p in ipairs(lamps(4)) do if even({ [key(p)] = true }, FOUR) then none = none + 1 end end; assert(none == 0)
local g, on = board(5, 103, 6, 22), {}; for _, p in ipairs(one) do on[key(p)] = true end
write('lights-out-single', 316, 122, 'The board with 5 rows. ' .. #one .. ' places are marked with a lit lamp: ' .. names(one) .. '. The other ' .. 25 - #one .. ' are dark.', { g.lamps(on) }, 'Only one lamp of the board is lit. If it stands in one of these ' .. #one .. ' places, it can be switched off. In the other ' .. 25 - #one .. ' places it cannot. On the board with 4 rows a single lamp never can.')

-- The board with 5 rows, all lit, with Back and Next, without a script (.turns in site/site.css)
if only == 'lights-out-game' then local l, s, o = solve(5, all(5)), all(5), {}; local b = board(5, 18, 6, 40)
  local function button(i, t, yes) return yes and ('<label class="btn" for="lamps%d">%s</label>'):format(i, t) or '<span></span>' end
  for k = 0, #l do if k > 0 then s = press(5, s, l[k]) end; local head, c = k == 0 and 'The start' or ('Press %d of %d'):format(k, #l), count(s); local lamp = c .. (c == 1 and ' lamp' or ' lamps') .. ' lit'
    o[#o + 1] = ('<input type="radio" name="lamps" id="lamps%d" aria-label="%s"%s><div><svg viewBox="0 0 236 212" role="img" aria-label="%s">%s</svg><p>%s%s%s</p></div>'):format(k, head, k == 0 and ' checked' or '', k == 0 and 'The start: all 25 lamps are lit.' or ('Press %d of %d, on the lamp %s. Now %s.'):format(k, #l, name(l[k]), lamp), b.lamps(s) .. (k > 0 and b.frame({ l[k] }) or ''),
      button(k - 1, 'Back', k > 0), ('<span><b>%s</b><br>%s</span>'):format(head, lamp), k < #l and button(k + 1, 'Next', true) or button(0, 'Again', true)) end; assert(count(s) == 0)
  local f = assert(io.open('lean/figures/lights-out-game.html', 'w')); f:write('<figure><div class="turns" role="radiogroup" aria-label="From all lamps lit to all lamps dark, press by press">\n', table.concat(o, '\n'), '\n</div>\n<figcaption>The board with 5 rows, all lit at the start. Press Next to see the next press. The frame shows the lamp that was just pressed. After ', #l, ' presses all lamps are dark.</figcaption></figure>\n'); f:close(); print('wrote lean/figures/lights-out-game.html') end

if only == 'lamp-cross' then local o, w, s = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }, 18, press(5, {}, { 2, 2 }); for _, p in ipairs(lamps(5)) do local x, y, yes = 80 + w * (p[2] - 2), 50 + w * (p[1] - 2), s[key(p)]; o[#o + 1] = ('<circle class="ft" cx="%s" cy="%s" r="5.4"/>'):format(n(x), n(y)); if yes then o[#o + 1] = ('<circle class="sa" cx="%s" cy="%s" r="6.4"/>'):format(n(x), n(y)) end end
  o[#o + 1] = '</svg>'; local m = assert(io.open('lean/motifs/lamp-cross.svg', 'w')); m:write(table.concat(o, '\n'), '\n'); m:close(); print('wrote lean/motifs/lamp-cross.svg') end
end
