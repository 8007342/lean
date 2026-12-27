-- The small picture of "No polynomial gives only primes" (lean/motifs/echo-jumps.svg): the values of n² + 1 grow, and in equal jumps the factor 2
-- comes back (n = 1, 5, 9, 13). Run from the repository root: lua tools/figures/prime-polynomial-motif.lua
local out = { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">', '<path class="sl" d="M8 78 H154"/>' }
local function X(n) return 14 + 11 * (n - 1) end
for i = 0, 2 do local a, b = X(1 + 4 * i), X(5 + 4 * i); out[#out + 1] = ('<path class="sa" d="M%d 72 Q%d %d %d 72"/>'):format(a, (a + b) // 2, 4, b) end
for n = 1, 13 do local hit = n % 4 == 1; assert(not hit or (n * n + 1) % 2 == 0)
  out[#out + 1] = ('<circle class="%s" cx="%d" cy="78" r="%s"/>'):format(hit and 'fa' or 'si', X(n), hit and '6' or '3') end
out[#out + 1] = '</svg>'
local w = assert(io.open('lean/motifs/echo-jumps.svg', 'w')); w:write(table.concat(out, '\n'), '\n'); w:close()
