-- The small picture of "Whole-number distances" (lean/motifs/whole-distances.svg): five points on a line with whole distances, and above it one more
-- point, off the line, whose distances to two of them are whole and to the others are not all whole.
-- Run from the repository root: lua tools/figures/anning-erdos-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local function whole(x) return math.abs(x - math.floor(x + 0.5)) < 1e-9 end
local line, off = { 0, 3, 4, 7, 9 }, { 3, 4 } -- the points (n, 0), and the point (3, 4)
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">', '<path class="si" d="M2 82 H158"/>' }
local function X(x) return 20 + 13 * x end
local function Y(y) return 82 - 15 * y end
local yes, no = {}, {}
for _, x in ipairs(line) do
  local d = math.sqrt((x - off[1]) ^ 2 + off[2] ^ 2)
  local t = whole(d) and yes or no
  t[#t + 1] = ('M%s %s L%s %s'):format(L.n(X(off[1])), L.n(Y(off[2])), L.n(X(x)), L.n(Y(0)))
end
assert(#yes == 2 and #no == 3) -- 5 and 4 are whole; the roots of 17, 32 and 52 are not
out[#out + 1] = '<path class="sl" d="' .. table.concat(no, ' ') .. '"/>'
out[#out + 1] = '<path class="sa" d="' .. table.concat(yes, ' ') .. '"/>'
for _, x in ipairs(line) do out[#out + 1] = ('<circle class="fa" cx="%s" cy="%s" r="5"/>'):format(L.n(X(x)), L.n(Y(0))) end
out[#out + 1] = ('<circle class="fi" cx="%s" cy="%s" r="5"/>'):format(L.n(X(off[1])), L.n(Y(off[2])))
out[#out + 1] = '</svg>'
local w = assert(io.open('lean/motifs/whole-distances.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
