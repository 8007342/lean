-- The question that always says no. For lean/explain/np-complete-fast.md.
-- Run from the repository root: lua tools/figures/np-complete-fast-needed.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L, F = require('ns_lib'), require('np_complete_fast_lib')
local box, line, mid = F.box, F.line, F.mid

local yes = function() return true end      -- universalLanguage in lean/LeanBoard/PNP/Test.lean
local no = function() return false end      -- emptyLanguage
local rules = { { 'leaves x as it is', function(s) return s end }, { 'leaves out every 0', function(s) return (s:gsub('0', '')) end }, { 'puts a 1 in front', function(s) return '1' .. s end } }
local x, body = '011', { mid(38, 18, 'x'), mid(196, 18, 'f(x)'), mid(282, 18, 'answers') }
for i, r in ipairs(rules) do
  local y, fx = 28 + (i - 1) * 50, r[2](x)
  assert(yes(x) ~= no(fx))
  body[#body + 1] = box(8, y, 60, 28) .. mid(38, y + 19, x) .. line(72, y + 14, 162, y + 14) .. box(166, y, 60, 28) .. mid(196, y + 19, fx) .. mid(282, y + 19, 'yes ≠ no') .. L.text(8, y + 43, 'f ' .. r[1])
end
L.write('np-complete-fast-needed', 320, 184,
  'Three rules f, tried on the string 011. One leaves it as it is, one leaves out the zeros, one puts a 1 in front. Each time the first question says yes, and the second says no.',
  body, 'The first question always says yes, and the second always says no. No rule f can help: whatever f(x) is, the second question says no to it. So the first question does not reduce to the second.')
