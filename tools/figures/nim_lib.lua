-- The four pictures of lean/explain/fibonacci-nim.md and the small picture lean/motifs/coins-split.svg. Who can force a win is found by
-- playing all games with the rules of lean/LeanBoard/Defs/FibonacciNim.lean. Each picture has
-- a small script fibonacci-nim-*.lua that names it.
local L = require('ns_lib')
return function(only)
local function write(name, ...) if name == only then L.write(name, ...) end end
local n = L.n
local F = { 1, 2 }; while F[#F] < 60 do F[#F + 1] = F[#F] + F[#F - 1] end
local isFib = {}; for _, v in ipairs(F) do isFib[v] = true end
local function split(m) local out = {}; for i = #F, 1, -1 do if F[i] <= m then out[#out + 1] = F[i]; m = m - F[i] end end; assert(m == 0); return out end
local memo = {}
local function canWin(c, limit) limit = math.min(c, limit); local k = c * 1000 + limit
  if memo[k] == nil then memo[k] = false; for t = 1, limit do if not canWin(c - t, 2 * t) then memo[k] = true; break end end end
  return memo[k] end
local function small(m) local s = split(m); return s[#s] end
for c = 1, 40 do for limit = 1, 2 * c do assert(canWin(c, limit) == (small(c) <= limit)) end end
local function coin(x, y, r, full) return ('<circle cx="%s" cy="%s" r="%s" style="fill:var(--ink);fill-opacity:%s;stroke:var(--ink)"/>'):format(n(x), n(y), n(r), full and '.75' or '.1') end
-- the coins of a pile, in the groups of its split; the smallest part is full
local function pile(body, m, x, y, step) local s = split(m)
  for i, part in ipairs(s) do for _ = 1, part do body[#body + 1] = coin(x, y, step * .4, i == #s); x = x + step end; x = x + step * .6 end; return x end
local function coins(k) return k .. (k == 1 and ' coin' or ' coins') end

local body, said, left, limit, y = {}, {}, 12, 11, 18
local other = { 2, 2, 2 }
for i = 1, 4 do local t, s = small(left), split(left); assert(t <= limit)
  local sum = #s > 1 and left .. ' = ' .. table.concat(s, ' + ') or tostring(left)
  body[#body + 1] = L.text(10, y, sum .. ': you take ' .. t); pile(body, left, 17, y + 17, 15); said[#said + 1] = sum .. ': you take ' .. t .. '.'
  left, limit = left - t, 2 * t
  if other[i] then assert(left > 0 and other[i] <= limit and not canWin(left, limit)); body[#body + 1] = L.text(10, y + 46, 'the other takes ' .. other[i] .. ' of ' .. left .. ' (at most ' .. limit .. ')'); said[#said + 1] = 'The other takes ' .. other[i] .. ' of ' .. left .. '.'
    left, limit = left - other[i], 2 * other[i] end
  y = y + 74 end
assert(left == 0)
write('fibonacci-nim-game', 310, y - 36, 'A whole game from 12 coins. ' .. table.concat(said, ' ') .. ' You have taken the last coin.', body,
  'One game from 12 coins. Before each of your moves the pile is split, and you take the smallest part, the full coins. The other player took 2 coins each time here, the most that was allowed.')

body, said = {}, {}
for m = 2, 21 do local i = m - 2; local x, y0 = 5 + 30 * (i % 10), 8 + 58 * (i // 10); local t, wins = small(m), canWin(m, m - 1)
  assert(wins == not isFib[m]); if wins then assert(not canWin(m - t, 2 * t)) end
  body[#body + 1] = ('<rect x="%d" y="%d" width="28" height="46" rx="4" style="fill:var(--ink);fill-opacity:%s;stroke:var(--%s)"/>'):format(x, y0, wins and '0' or '.28', wins and 'line' or 'ink')
  body[#body + 1] = L.text(x + 14, y0 + 19, tostring(m), 'middle'); body[#body + 1] = L.text(x + 14, y0 + 38, wins and tostring(t) or '–', 'middle')
  said[#said + 1] = m .. (wins and ': take ' .. t or ': no winning move') end
write('fibonacci-nim-piles', 310, 120, 'The piles from 2 to 21 coins, each with a winning first move. ' .. table.concat(said, '; ') .. '.', body,
  'Above, the number of coins. Below, a winning first move: the smallest part of the split. The dark boxes are the Fibonacci numbers 2, 3, 5, 8, 13 and 21. There no first move wins.')

body, said = {}, {}
for i = 1, 4 do local a, b, y0 = F[i], F[i + 2], 30 + 46 * (i - 1); assert(2 * a < b)
  body[#body + 1] = L.text(10, y0 - 9, 'you take ' .. a .. ': limit ' .. 2 * a .. ', next part at least ' .. b)
  for c = 1, b do body[#body + 1] = coin(18 + 18 * (c - 1), y0 + 7, 7, c <= 2 * a) end; said[#said + 1] = a .. ' doubled is ' .. 2 * a .. ', less than ' .. b .. '.' end
write('fibonacci-nim-gap', 310, 194, 'Four lines of coins. ' .. table.concat(said, ' '), body,
  'The next part of the split is at least the Fibonacci number two places further on. The full coins are the most that the other player may take of it. Some coins are always left.')

body, said = {}, {}
for k = 1, 7 do local rest, y0 = 8 - k, 20 + 26 * (k - 1); assert(small(rest) <= 2 * k)
  body[#body + 1] = L.text(10, y0, 'take ' .. k); pile(body, rest, 70, y0 - 4, 15)
  body[#body + 1] = L.text(302, y0, small(rest) .. ' ≤ ' .. 2 * k, 'end'); said[#said + 1] = ('Take %d: %d left, smallest part %d, limit %d.'):format(k, rest, small(rest), 2 * k) end
write('fibonacci-nim-fill', 310, 192, 'All first moves from a pile of 8. ' .. table.concat(said, ' '), body,
  'All first moves from 8 coins, and what is left. The full coins are the smallest part of the rest. On the right: this part is never larger than the new limit, so the other player can take it.')

local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }
local x = 14
for i, part in ipairs(split(12)) do for c = 0, part - 1 do local cx, cy = x + 16 * (c % 4), 84 - 16 * (c // 4)
  out[#out + 1] = ('<circle class="%s" cx="%d" cy="%d" r="6.5"/>'):format(i == 3 and 'fa' or 'ft', cx, cy); if i < 3 then out[#out + 1] = ('<circle class="sl" cx="%d" cy="%d" r="6.5"/>'):format(cx, cy) end end
  x = x + 16 * math.min(part, 4) + 10 end
out[#out + 1] = '<path class="sa" d="M146 70V42M140 49L146 41L152 49"/>'
out[#out + 1] = '</svg>'
if only == 'coins-split' then local m = assert(io.open('lean/motifs/coins-split.svg', 'w')); m:write(table.concat(out, '\n'), '\n'); m:close() end
end
