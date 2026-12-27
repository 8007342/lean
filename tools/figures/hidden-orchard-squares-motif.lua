-- The small picture of "Hidden squares in the orchard" (lean/motifs/hidden-trees.svg): you stand at the lower left. The trees (x, y) with x up to 7
-- and y up to 4. Trees that can be seen are full, hidden ones are rings. The lines go to the hidden trees behind (1, 1) and (3, 2), (2, 1).
-- Run from the repository root: lua tools/figures/hidden-orchard-squares-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local function gcd(a, b) while b ~= 0 do a, b = b, a % b end; return a end
local function X(x) return 10 + 20 * x end
local function Y(y) return 90 - 20 * y end
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }
local d = {}
for _, t in ipairs({ { 4, 4 }, { 6, 4 }, { 6, 3 } }) do
  assert(gcd(t[1], t[2]) > 1)
  d[#d + 1] = ('M%d %d L%d %d'):format(X(0), Y(0), X(t[1]), Y(t[2]))
end
out[#out + 1] = '<path class="sl" d="' .. table.concat(d, ' ') .. '"/>'
for x = 1, 7 do for y = 1, 4 do
  local see = gcd(x, y) == 1
  out[#out + 1] = ('<circle class="%s" cx="%d" cy="%d" r="%s"/>'):format(see and 'fa' or 'si', X(x), Y(y), see and '4.5' or '4')
end end
out[#out + 1] = ('<circle class="fi" cx="%d" cy="%d" r="5"/>'):format(X(0), Y(0))
out[#out + 1] = '</svg>'
local w = assert(io.open('lean/motifs/hidden-trees.svg', 'w'))
w:write(table.concat(out, '\n'), '\n'); w:close()
