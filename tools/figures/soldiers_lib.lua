-- The five pictures of lean/explain/conway-soldiers.md and the small picture lean/motifs/peg-army.svg. The armies and the moves are read
-- from lean/LeanBoard/Soldiers/Moves.lean and played here; the weights are those of Soldiers/Weights.lean, seen from a square on row 5.
-- Each picture has
-- a small script conway-soldiers-*.lua that names it.
local L = require('ns_lib')
return function(only)
local function write(name, ...) if name == only then L.write(name, ...) end end
local n = L.n
local INK, LINE = 'style="fill:var(--ink)"', 'style="fill:none;stroke:var(--line)"'
local function minus(v) return (tostring(v):gsub('-', '−')) end

-- the games
local f = assert(io.open('lean/LeanBoard/Soldiers/Moves.lean')); local src = f:read('a'); f:close()
local function numbers(t, k) local out, row = {}, {}
  for v in t:gmatch('%-?%d+') do row[#row + 1] = math.tointeger(tonumber(v)); if #row == k then out[#out + 1] = row; row = {} end end
  assert(#row == 0); return out end
local function key(x, y) return x .. ',' .. y end
local function game(army, moves)
  local A, boards, box = {}, {}, { 99, -99, 99, -99 }
  local function copy() local b = {}; for k, p in pairs(A) do b[k] = p; box = { math.min(box[1], p[1]), math.max(box[2], p[1]), math.min(box[3], p[2]), math.max(box[4], p[2]) } end; return b end
  for _, p in ipairs(army) do assert(p[2] <= 0 and not A[key(p[1], p[2])]); A[key(p[1], p[2])] = p end
  boards[1] = { pegs = copy() }
  for _, m in ipairs(moves) do
    local x, y, dx, dy = table.unpack(m); local a, b, c = key(x, y), key(x + dx, y + dy), key(x + 2 * dx, y + 2 * dy)
    assert(math.abs(dx) + math.abs(dy) == 1 and A[a] and A[b] and not A[c], 'not allowed')
    A[a], A[b], A[c] = nil, nil, { x + 2 * dx, y + 2 * dy }
    boards[#boards + 1] = { pegs = copy(), from = { x, y }, over = { x + dx, y + dy }, to = A[c] }
  end
  return boards, box
end
local function part(from) return src:sub((assert(src:find(from, 1, true)))) end
local two = part('theorem row_two')
local small, box2 = game(numbers(two:match('{(.-)}'), 2), numbers(two:match('%[(.-)%]'), 4))
local army = numbers(part('def twenty'):match('{(.-)}'), 2)
local big, box4 = game(army, numbers(part('def nineteenMoves'):match('%[(.-)%]'), 4))
assert(#small == 4 and #army == 20 and #big == 20)

local function draw(body, B, box, X0, Y0, U, r)
  local w, h = box[2] - box[1] + 1, box[4] - box[3] + 1
  local function X(x) return X0 + U * (x - box[1] + .5) end
  local function Y(y) return Y0 + U * (box[4] - y + .5) end
  local d = {}
  for i = 0, h do d[#d + 1] = ('M%s %sh%s'):format(n(X0), n(Y0 + U * i), n(U * w)) end
  for i = 0, w do d[#d + 1] = ('M%s %sv%s'):format(n(X0 + U * i), n(Y0), n(U * h)) end
  body[#body + 1] = ('<path %s d="%s"/>'):format(LINE, table.concat(d))
  body[#body + 1] = ('<path style="fill:none;stroke:var(--ink);stroke-width:2.2" d="M%s %sh%s"/>'):format(n(X0), n(Y0 + U * box[4]), n(U * w))
  local list = {}
  for _, p in pairs(B.pegs) do list[#list + 1] = p end
  table.sort(list, function(a, b) if a[2] ~= b[2] then return a[2] > b[2] end return a[1] < b[1] end)
  for _, p in ipairs(list) do body[#body + 1] = ('<circle cx="%s" cy="%s" r="%s" %s/>'):format(n(X(p[1])), n(Y(p[2])), n(r), INK) end
  if B.to then
    local x, y, s = X(B.over[1]), Y(B.over[2]), r * .8
    body[#body + 1] = ('<circle cx="%s" cy="%s" r="%s" style="fill:none;stroke:var(--ink);stroke-dasharray:2 1.6"/>'):format(n(X(B.from[1])), n(Y(B.from[2])), n(r))
    body[#body + 1] = ('<path style="fill:none;stroke:var(--ink)" d="M%s %sl%s %sm0 -%sl-%s %s"/>'):format(n(x - s), n(y - s), n(2 * s), n(2 * s), n(2 * s), n(2 * s), n(2 * s))
    body[#body + 1] = ('<circle cx="%s" cy="%s" r="%s" style="fill:none;stroke:var(--ink)"/>'):format(n(X(B.to[1])), n(Y(B.to[2])), n(r + 1.7))
  end
end
local function names(list) local t = {}; for i = 2, #list do local b = list[i]
  t[#t + 1] = minus(('Move %d: from (%d, %d) over (%d, %d) to (%d, %d).'):format(i - 1, b.from[1], b.from[2], b.over[1], b.over[2], b.to[1], b.to[2])) end; return table.concat(t, ' ') end

local body = {}
for i, B in ipairs(small) do local x = 10 + 82 * (i - 1); draw(body, B, box2, x, 26, 20, 6.5); body[#body + 1] = L.text(x + 30, 17, i == 1 and 'start' or 'move ' .. i - 1, 'middle') end
assert(box2[1] == -2 and box2[2] == 0 and box2[4] == 2)
write('conway-soldiers-small', 326, 26 + 20 * (box2[4] - box2[3] + 1) + 10, 'Four boards. Four pegs start below the line: three on row 0, and one under the right one of them. ' .. names(small) .. ' The last peg is on row 2.', body,
  'Four pegs and three moves. The thick line lies between row 0 and row 1. A ring marks the peg that has just landed. The dashed circle is where it came from, and the cross is the peg that is taken away.')

body = {}
local U, w, h = 11, 11 * (box4[2] - box4[1] + 1), 11 * (box4[4] - box4[3] + 1)
for i, B in ipairs(big) do local c, r = (i - 1) % 4, (i - 1) // 4
  local x, y = 8 + (w + 8) * c, 20 + (h + 24) * r
  draw(body, B, box4, x, y, U, 3.6); body[#body + 1] = L.text(x + w / 2, y - 5, i == 1 and 'start' or 'move ' .. i - 1, 'middle') end
do local last = 0; for _, p in pairs(big[20].pegs) do last = last + 1; assert(p[2] == 4) end; assert(last == 1) end
write('conway-soldiers-game', 8 + 4 * (w + 8), 5 * (h + 24), 'Twenty boards: the army of 20 pegs, and the board after each of the 19 moves. The squares are pairs: how far right, and which row. ' .. names(big) .. ' One peg is left, on row 4.', body,
  'The whole game, line by line from left to right. Each move takes one peg away, so 19 moves leave one peg. It stands on row 4. The marks are those of the picture before.')

-- the weights
local g = 2 / (1 + math.sqrt(5)); assert(math.abs(g + g * g - 1) < 1e-12)
local up = { [0] = '⁰', '¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹' }
local function power(k) return k == 0 and '1' or k == 1 and 'g' or 'g' .. up[k] end
local function dec(v) return ('%.3f'):format(v) end
body = {}
for y = 5, -1, -1 do for x = -3, 3 do local k = math.abs(x) + 5 - y
  body[#body + 1] = ('<rect x="%d" y="%d" width="28" height="28" style="fill:var(--ink);fill-opacity:%s;stroke:var(--line)"/>'):format(54 + 28 * (x + 3), 8 + 28 * (5 - y), n(.45 * g ^ k, 3))
  body[#body + 1] = L.text(68 + 28 * (x + 3), 27 + 28 * (5 - y), power(k), 'middle') end
  body[#body + 1] = L.text(48, 27 + 28 * (5 - y), 'row ' .. minus(y), 'end')
  body[#body + 1] = L.text(260, 27 + 28 * (5 - y), dec(g ^ (5 - y))) end
body[#body + 1] = '<path style="fill:none;stroke:var(--ink);stroke-width:2.2" d="M54 148h196"/>'
write('conway-soldiers-weights', 310, 212, 'The squares of the rows 5 to −1 in seven columns. The square in the middle of row 5 has the weight 1. Its neighbours have the weight g, the next ones g squared, and so on. On row 0, under the chosen square, the weight is g to the fifth power, 0.090.', body,
  'The chosen square is in the middle of row 5. With each step away from it the weight is multiplied by g. The numbers on the right belong to the middle column.')

body = {}
local cases = { { -2, 'towards it' }, { -1, 'past it' }, { 0, 'away from it' } }
for i, c in ipairs(cases) do local y = 40 + 74 * (i - 1)
  for x = -2, 2 do body[#body + 1] = ('<rect x="%d" y="%d" width="30" height="30" style="fill:var(--ink);fill-opacity:%s;stroke:var(--line)"/>'):format(10 + 30 * (x + 2), y, n(.45 * g ^ math.abs(x), 3)); body[#body + 1] = L.text(25 + 30 * (x + 2), y + 20, power(math.abs(x)), 'middle') end
  local a, b = 25 + 30 * (c[1] + 2), 25 + 30 * (c[1] + 4)
  body[#body + 1] = ('<path style="fill:none;stroke:var(--ink);stroke-width:1.6" d="M%d %dQ%d %d %d %d"/>'):format(a, y - 3, (a + b) // 2, y - 32, b, y - 3)
  body[#body + 1] = ('<path style="fill:none;stroke:var(--ink);stroke-width:1.6" d="%s"/>'):format(L.head(b, y - 3, 30, 29, 7))
  local before, after = g ^ math.abs(c[1]) + g ^ math.abs(c[1] + 1), g ^ math.abs(c[1] + 2)
  assert(after <= before + 1e-12 and (i > 1 or math.abs(after - before) < 1e-12))
  body[#body + 1] = L.text(172, y + 2, c[2]); body[#body + 1] = L.text(172, y + 24, dec(before) .. ' → ' .. dec(after)) end
write('conway-soldiers-jumps', 310, 226, 'Three jumps on the row of the chosen square. Towards it: 1.000 before, 1.000 after. Past it: 1.618 before, 0.618 after. Away from it: 1.618 before, 0.382 after.', body,
  'The square with 1 is the chosen one. The numbers on the right are the weight of the two pegs before the jump, and of the one peg after it. Only the jump towards the chosen square loses nothing.')

body = {}
local x, sum = 10, 0
for k = 0, 11 do local v = g ^ (k + 2); sum = sum + v
  -- a row: its middle square, and the squares to both sides
  local row = g ^ (5 + k); for s = 1, 200 do row = row + 2 * g ^ (5 + k + s) end; assert(math.abs(row - v) < 1e-12)
  body[#body + 1] = ('<rect x="%s" y="34" width="%s" height="34" style="fill:var(--ink);fill-opacity:%s;stroke:var(--ink)"/>'):format(n(x), n(300 * v), k % 2 == 0 and '.3' or '.1')
  if k < 3 then body[#body + 1] = L.text(x + 150 * v, 56, dec(v), 'middle'); body[#body + 1] = L.text(x + 150 * v, 86, k == 0 and 'row 0' or minus(-k), 'middle') end
  x = x + 300 * v end
assert(sum < 1 and sum > .99)
body[#body + 1] = '<path style="fill:none;stroke:var(--ink)" d="M10 26v-8h300v8"/>'; body[#body + 1] = L.text(160, 13, 'all together: 1', 'middle')
write('conway-soldiers-halfplane', 320, 96, 'A bar of length 1, cut into parts. Row 0 weighs 0.382, row −1 weighs 0.236, row −2 weighs 0.146, row −3 weighs 0.090, and so on without end. Together they fill the bar.', body,
  'The weight of whole rows, seen from a square on row 5. Row 0 weighs g², row −1 weighs g³, and so on. All rows together fill the bar of length 1.')

-- the small picture
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }
local function X(v) return 85 + 10 * v end
local function Y(v) return 55 - 10 * v end
for y = 5, -4, -1 do out[#out + 1] = ('<path class="sl" d="M10 %dh140"/>'):format(Y(y) + 5) end
out[#out + 1] = '<path class="si" d="M10 50h140"/>'
for _, p in ipairs(army) do out[#out + 1] = ('<circle class="fi" cx="%d" cy="%d" r="3.6"/>'):format(X(p[1]), Y(p[2])) end
out[#out + 1] = ('<circle class="fa" cx="%d" cy="%d" r="4.2"/>'):format(X(0), Y(4))
out[#out + 1] = ('<circle class="sa dash" cx="%d" cy="%d" r="4"/>'):format(X(0), Y(5))
out[#out + 1] = '</svg>'
if only == 'peg-army' then local m = assert(io.open('lean/motifs/peg-army.svg', 'w')); m:write(table.concat(out, '\n'), '\n'); m:close() end
end
