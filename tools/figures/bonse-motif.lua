-- The small picture of "30 is the last number of its kind" (lean/motifs/product-overtakes.svg): for n = 1 to 6, the square of the next prime (thin)
-- and the product of the first n primes (full), by the logarithm. Run from the repository root: lua tools/figures/bonse-motif.lua
local P, A, out = { 2, 3, 5, 7, 11, 13, 17 }, 1, { '<svg viewBox="0 0 160 100" xmlns="http://www.w3.org/2000/svg">' }
for n = 1, 6 do
  A = A * P[n]; local x, h, s = 12 + 24 * (n - 1), 18 * math.log(A, 10), 18 * math.log(P[n + 1] ^ 2, 10)
  assert((h > s) == (n >= 4))
  out[#out + 1] = ('<rect class="si" x="%d" y="%.1f" width="8" height="%.1f"/>'):format(x, 92 - s, s)
  out[#out + 1] = ('<rect class="%s" x="%d" y="%.1f" width="8" height="%.1f"/>'):format(n >= 4 and 'fa' or 'ft', x + 9, 92 - h, h)
end
out[#out + 1] = '<path class="sl" d="M6 92 H154"/>'; out[#out + 1] = '</svg>'
local w = assert(io.open('lean/motifs/product-overtakes.svg', 'w')); w:write(table.concat(out, '\n'), '\n'); w:close()
