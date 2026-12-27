-- The six pictures of lean/explain/kings.md and the small picture lean/motifs/league-arrows.svg. The league of four teams is read from
-- lean/LeanBoard/Kings/Attack.lean, and who is a king is computed with the definitions of lean/LeanBoard/Defs/Kings.lean. Each picture has
-- a small script kings-*.lua that names it. The teams 0, 1, 2, 3 of the Lean file are called A, B, C, D.
local L = require('ns_lib')
return function(only)
local function write(name, ...) if name == only then L.write(name, ...) end end
local n = L.n
local NAME = { 'A', 'B', 'C', 'D' }

-- beat[a][b] says that team a has beaten team b
local function isLeague(beat, m) for a = 1, m do if beat[a][a] then return false end; for b = a + 1, m do if (beat[a][b] == true) == (beat[b][a] == true) then return false end end end; return true end
local function through(beat, m, k, t) for w = 1, m do if beat[k][w] and beat[w][t] then return w end end end
local function isKing(beat, m, k) for t = 1, m do if t ~= k and not beat[k][t] and not through(beat, m, k, t) then return false end end; return true end
local function wins(beat, m, a) local s = 0; for t = 1, m do if beat[a][t] then s = s + 1 end end; return s end
local function empty(m) local b = {}; for a = 1, m do b[a] = {} end; return b end

local f = assert(io.open('lean/LeanBoard/Kings/Attack.lean')); local src = f:read('a'); f:close()
local list = assert(src:match('def four %(a b : Fin 4%) : Prop :=%s*%(a, b%) ∈ %[(.-)%]')):gsub('Fin 4', '')
local digits = {}; for d in list:gmatch('%d') do digits[#digits + 1] = tonumber(d) + 1 end
local games, four = {}, empty(4); for i = 1, #digits, 2 do games[#games + 1] = { digits[i], digits[i + 1] }; four[digits[i]][digits[i + 1]] = true end
assert(#games == 6 and isLeague(four, 4))

local function arrow(x, y, X, Y, r, r2, dashed) r2 = r2 or r; local l = math.sqrt((X - x) ^ 2 + (Y - y) ^ 2); local dx, dy = (X - x) / l, (Y - y) / l
  return ('<path d="M%s %sL%s %s%s" style="fill:none;stroke:var(--ink);stroke-width:1.4%s"/>'):format(n(x + r * dx), n(y + r * dy), n(X - r2 * dx), n(Y - r2 * dy), dashed and '' or L.head(X - r2 * dx, Y - r2 * dy, dx, dy, 7), dashed and ';stroke-dasharray:4 4' or '') end
local function team(x, y, name, full) return ('<circle cx="%s" cy="%s" r="13" style="fill:var(--ink);fill-opacity:%s;stroke:var(--ink)"/>'):format(n(x), n(y), full and '.12' or '0') .. L.text(x, y + 5, name, 'middle') end
local function box(x, y, w, h) return ('<rect x="%s" y="%s" width="%s" height="%s" rx="8" style="fill:none;stroke:var(--line)"/>'):format(n(x), n(y), n(w), n(h)) end

local at, body, said = { { 26, 24 }, { 126, 24 }, { 126, 124 }, { 26, 124 } }, {}, {}
for _, g in ipairs(games) do local a, b = at[g[1]], at[g[2]]; body[#body + 1] = arrow(a[1], a[2], b[1], b[2], 15) end
for a = 1, 4 do body[#body + 1] = team(at[a][1], at[a][2], NAME[a]); local l = {}; for b = 1, 4 do if four[a][b] then l[#l + 1] = NAME[b] end end
  local s = NAME[a] .. ' beat ' .. table.concat(l, ' and '); body[#body + 1] = L.text(172, 14 + 30 * a, s); said[#said + 1] = s .. '.' end
write('kings-league', 310, 148, 'A league of four teams, with an arrow for each of the six games. ' .. table.concat(said, ' '), body,
  'Four teams and six games. Each arrow goes from the winner to the loser. Which of the teams are kings?')

body, said = {}, {}; local kings = 0
for k = 1, 4 do local y, x = 22 + 34 * (k - 1), 34; local king = isKing(four, 4, k); if king then kings = kings + 1 end; body[#body + 1] = team(18, y, NAME[k], king)
  for t = 1, 4 do if t ~= k then local w = through(four, 4, k, t); local s = four[k][t] and NAME[k] .. ' beat ' .. NAME[t] or w and NAME[k] .. ', ' .. NAME[w] .. ', ' .. NAME[t] or 'none for ' .. NAME[t]
    assert((not four[k][t] and not w) == (s:sub(1, 4) == 'none')); body[#body + 1] = L.text(x + 10, y + 5, s); x = x + 72
    said[#said + 1] = four[k][t] and s .. '.' or w and NAME[k] .. ' beat ' .. NAME[w] .. ', and ' .. NAME[w] .. ' beat ' .. NAME[t] .. '.' or NAME[k] .. ' has no answer to ' .. NAME[t] .. '.' end end
  body[#body + 1] = L.text(306, y + 5, king and 'king' or 'no king', 'end') end
assert(kings == 3 and not isKing(four, 4, 3))
write('kings-answer', 310, 146, 'The answers of each team to the three others. ' .. table.concat(said, ' ') .. ' A, B and D are kings, and C is not.', body,
  'The answers of each team. “A, B, D” means: A beat B, and B beat D. C has no answer to B, because C beat only D, and D did not beat B.')

-- u has beaten three teams; v has beaten u and all three
body = {}; local mid = { { 155, 62 }, { 155, 102 }, { 155, 142 } }
for _, p in ipairs(mid) do body[#body + 1] = arrow(50, 102, p[1], p[2], 15, 10); body[#body + 1] = arrow(260, 102, p[1], p[2], 15, 10); body[#body + 1] = ('<circle cx="%d" cy="%d" r="8" style="fill:none;stroke:var(--ink)"/>'):format(p[1], p[2]) end
body[#body + 1] = ('<path d="M252 90C225 20 85 20 57 88%s" style="fill:none;stroke:var(--ink);stroke-width:1.4"/>'):format(L.head(57, 88, -28, 68, 7))
body[#body + 1] = team(50, 102, 'u', true); body[#body + 1] = team(260, 102, 'v'); body[#body + 1] = L.text(50, 136, #mid .. ' wins', 'middle'); body[#body + 1] = L.text(260, 136, 'at least ' .. #mid + 1, 'middle'); body[#body + 1] = L.text(155, 22, 'v beat u too', 'middle')
write('kings-most', 310, 160, 'Team u has beaten three teams. Team v has beaten u, and the same three teams. So u has 3 wins and v has at least 4.', body,
  'If u has no answer to v, then v has beaten u and every team that u has beaten. So v has more wins than u.')

body = { box(8, 26, 92, 126), box(214, 26, 88, 126), L.text(54, 18, 'beat x', 'middle'), L.text(258, 18, 'lost to x', 'middle'), arrow(54, 54, 157, 89, 15), arrow(157, 89, 214, 89, 15, 1), arrow(54, 54, 34, 96, 15, 10), arrow(34, 96, 72, 128, 9, 10) }
for _, p in ipairs({ { 34, 96 }, { 72, 128 }, { 242, 62 }, { 272, 90 }, { 240, 122 } }) do body[#body + 1] = ('<circle cx="%d" cy="%d" r="8" style="fill:none;stroke:var(--ink)"/>'):format(p[1], p[2]) end
body[#body + 1] = team(54, 54, 'y', true); body[#body + 1] = team(157, 89, 'x')
write('kings-next', 310, 160, 'Left, the teams that have beaten x, with y among them. Right, the teams that have lost to x. An arrow goes from y to x, and one from x to the right box. Inside the left box, y comes to every team in one or two steps.', body,
  'Team y has beaten x. Inside the left box y has an answer to each team. The teams on the right have lost to x, so there y can say: I beat x, and x beat you.')

local best = function(set) local b; for _, a in ipairs(set) do local s = 0; for _, t in ipairs(set) do if four[a][t] then s = s + 1 end end; if not b or s > b[2] then b = { a, s } end end; return b[1] end
local set, found = { 1, 2, 3, 4 }, {}
for i = 1, 3 do found[i] = best(set); assert(isKing(four, 4, found[i])); set = {}; for a = 1, 4 do if four[a][found[i]] then set[#set + 1] = a end end end
assert(found[1] ~= found[2] and found[2] ~= found[3] and found[3] ~= found[1]); local X, Y, Z = NAME[found[1]], NAME[found[2]], NAME[found[3]]
body = { arrow(155, 60, 55, 60, 15), arrow(255, 60, 155, 60, 15), team(55, 60, X, true), team(155, 60, Y, true), team(255, 60, Z, true), L.text(55, 30, 'x', 'middle'), L.text(155, 30, 'y', 'middle'), L.text(255, 30, 'z', 'middle'),
  L.text(55, 96, 'lost to y', 'middle'), L.text(255, 96, 'beat y', 'middle') }
write('kings-three', 310, 110, ('Three kings of the league above. x is %s, y is %s and z is %s. y has beaten x, and z has beaten y.'):format(X, Y, Z), body,
  ('The three kings that this way finds in the league above: first %s, then %s, then %s. The first has lost to y and the third has beaten y, so they are not the same.'):format(X, Y, Z))

-- all leagues with 1 to 5 teams, by their number of kings
body, said = {}, {}; for k = 1, 5 do body[#body + 1] = L.text(64 + 44 * k, 34, tostring(k), 'middle') end; body[#body + 1] = L.text(196, 14, 'kings', 'middle'); body[#body + 1] = L.text(8, 34, 'teams')
for m = 1, 5 do local pairsOf = {}; for a = 1, m do for b = a + 1, m do pairsOf[#pairsOf + 1] = { a, b } end end; local c = { 0, 0, 0, 0, 0 }
  for bits = 0, (1 << #pairsOf) - 1 do local beat = empty(m); for i, p in ipairs(pairsOf) do if bits >> (i - 1) & 1 == 1 then beat[p[1]][p[2]] = true else beat[p[2]][p[1]] = true end end
    local k, champion, most = 0, false, 0; for a = 1, m do if isKing(beat, m, a) then k = k + 1 end; most = math.max(most, wins(beat, m, a)) end; champion = most == m - 1
    for a = 1, m do if wins(beat, m, a) == most then assert(isKing(beat, m, a)) end end; assert(champion and k == 1 or not champion and k >= 3); c[k] = c[k] + 1 end
  assert(c[2] == 0); local y = 34 + 26 * m; body[#body + 1] = L.text(24, y, tostring(m), 'middle'); for k = 1, 5 do body[#body + 1] = L.text(64 + 44 * k, y, k > m and '' or tostring(c[k]), 'middle') end
  said[#said + 1] = ('%d: %s'):format(m, table.concat(c, ', ')) end
body[#body + 1] = '<rect x="131" y="20" width="42" height="152" rx="8" style="fill:var(--ink);fill-opacity:.08;stroke:none"/>'; body[#body + 1] = '<path d="M8 42H302" style="stroke:var(--line);fill:none"/>'
write('kings-count', 310, 178, 'For each number of teams from 1 to 5, how many leagues have one, two, three, four or five kings. ' .. table.concat(said, '; ') .. '. No league has two.', body,
  'A program went through all leagues with up to five teams and counted the kings. Each row is a number of teams. The grey column, two kings, has only zeros.')

if only == 'league-arrows' then
  local p, out = { { 46, 18 }, { 114, 18 }, { 114, 82 }, { 46, 82 } }, { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }
  for _, g in ipairs(games) do local a, b = p[g[1]], p[g[2]]; local l = math.sqrt((b[1] - a[1]) ^ 2 + (b[2] - a[2]) ^ 2); local dx, dy = (b[1] - a[1]) / l, (b[2] - a[2]) / l; local X, Y = b[1] - 12 * dx, b[2] - 12 * dy
    out[#out + 1] = ('<path class="sa" d="M%s %sL%s %s%s"/>'):format(n(a[1] + 12 * dx), n(a[2] + 12 * dy), n(X), n(Y), L.head(X, Y, dx, dy, 6)) end
  for a = 1, 4 do out[#out + 1] = ('<circle class="%s" cx="%d" cy="%d" r="9"/>'):format('ft', p[a][1], p[a][2]) end
  out[#out + 1] = '</svg>'; local m = assert(io.open('lean/motifs/league-arrows.svg', 'w')); m:write(table.concat(out, '\n'), '\n'); m:close() end
end
