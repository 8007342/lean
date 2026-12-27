-- The step "Cut what is too long" of lean/explain/reduction-to-np.md: x = 100100, the rule f "leave out every 0" (ReductionExample.lean),
-- the limit p(m) = m + 1 for the certificates of B, and a certificate w of 5 bits. Here |f(x)| <= |x|, so q(n) = n and the limit for A is p(6) = 7.
-- The checker for A keeps the first p(|f(x)|) bits of w, as cutChecker does in ClosureNP.lean.
-- Run from the repository root: lua tools/figures/reduction-to-np-cut.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L = require('ns_lib')
local x, w = '100100', '10110'
local fx = x:gsub('0', '')
local function p(m) return m + 1 end
local limit, limitA = p(#fx), p(#x)
assert(fx == '11' and limit == 3 and limitA == 7 and #w > limit and #w <= limitA)
local kept = w:sub(1, limit)
local X, B = 92, 24
local body = {}
local function row(y, name, s, dead)
  body[#body + 1] = L.text(X - 10, y + 16, name, 'end')
  for i = 1, #s do
    local l, out = X + (i - 1) * B, dead and i > dead
    body[#body + 1] = '<g class="arrow' .. (out and ' dashed' or '') .. '"><path d="M' .. l .. ' ' .. y .. ' h' .. B .. ' v' .. B .. ' h-' .. B .. ' Z"/></g>'
    body[#body + 1] = L.text(l + B / 2, y + 16, s:sub(i, i), 'middle')
  end
end
row(10, 'x', x); row(50, 'f(x)', fx); row(98, 'w', w, limit); row(152, 'what B sees', kept)
body[#body + 1] = L.text(X + #fx * B + 10, 66, '2 bits, so at most p(2) = 3')
local cx = X + limit * B
body[#body + 1] = '<g class="arrow"><path d="M' .. cx .. ' 88 V132"/></g>'
body[#body + 1] = L.text(cx + 5, 138, 'cut here')
local ax = X + limit * B / 2
body[#body + 1] = '<g class="arrow"><path d="M' .. ax .. ' 126 V146 ' .. L.head(ax, 146, 0, 1, 6) .. '"/></g>'
L.write('reduction-to-np-cut', 320, 186,
  'Four rows of boxes. The question x is ' .. x .. '. Without its zeros it is f of x, ' .. fx .. ', with 2 bits, so a certificate for B may have at most 3 bits. The certificate w is ' .. w .. ', with 5 bits. It is cut after the third, and only ' .. kept .. ' is seen by the checker of B.',
  body,
  'An example with p(m) = m + 1. For x with 6 bits, A may allow p(6) = 7 bits, so w with 5 bits counts for A. For B and f(x) the limit is 3. The checker for A cuts w there.')
