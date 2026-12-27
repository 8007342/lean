-- The small picture of "Bars on a board" (lean/motifs/diagonal-colours.svg): a board with 6 rows and 10 columns. The squares with one of four
-- diagonal colours are full. A flat and an upright bar of 4 squares lie on it, and each has one full square.
-- Run from the repository root: lua tools/figures/bar-tiling-motif.lua
local out, U = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }, 14
local function X(c) return 10 + U * c end
local function Y(r) return 8 + U * r end
local function hits(r, c, dr, dc) local n = 0; for i = 0, 3 do if (r + i * dr + c + i * dc) % 4 == 1 then n = n + 1 end end; return n end
assert(hits(1, 2, 0, 1) == 1 and hits(1, 8, 1, 0) == 1)
for r = 0, 5 do for c = 0, 9 do local on = (r + c) % 4 == 1
  out[#out + 1] = ('<rect class="%s" x="%d" y="%d" width="%d" height="%d"/>'):format(on and 'ft' or 'sl', X(c), Y(r), U, U) end end
out[#out + 1] = ('<rect class="sa" x="%d" y="%d" width="%d" height="%d" rx="4"/>'):format(X(2) + 2, Y(1) + 2, 4 * U - 4, U - 4)
out[#out + 1] = ('<rect class="sa" x="%d" y="%d" width="%d" height="%d" rx="4"/>'):format(X(8) + 2, Y(1) + 2, U - 4, 4 * U - 4)
out[#out + 1] = '</svg>'
local w = assert(io.open('lean/motifs/diagonal-colours.svg', 'w')); w:write(table.concat(out, '\n'), '\n'); w:close()
