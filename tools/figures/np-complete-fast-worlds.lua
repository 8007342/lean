-- The two cases. For lean/explain/np-complete-fast.md.
-- Run from the repository root: lua tools/figures/np-complete-fast-worlds.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L, F = require('ns_lib'), require('np_complete_fast_lib')
local box, dot, mid = F.box, F.dot, F.mid

L.write('np-complete-fast-worlds', 320, 214,
  'Two drawings side by side. Left, if P equals NP: one box for both, and B is in it. Right, if P is not NP: a small box P inside a larger box NP, and B lies in NP but outside P. Under both stands: nobody knows which one is right.',
  { mid(76, 18, 'if P = NP'), box(8, 30, 136, 140), mid(76, 52, 'P = NP'), dot(76, 112), L.text(86, 117, 'B'),
    mid(244, 18, 'if P ≠ NP'), box(176, 30, 136, 140), L.text(186, 52, 'NP'), box(186, 90, 68, 70), mid(220, 130, 'P'), dot(280, 86), L.text(290, 91, 'B'),
    mid(160, 200, 'Nobody knows which one is right.') },
  'The dot is an NP-complete question B. On the left it is in P, so it is fast. On the right it is not in P. The theorem says that there is no third case, such as P ≠ NP with a fast B.')
