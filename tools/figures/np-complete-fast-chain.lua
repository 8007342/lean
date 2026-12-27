-- Two rules in a row. For lean/explain/np-complete-fast.md.
-- Run from the repository root: lua tools/figures/np-complete-fast-chain.lua
package.path = 'tools/figures/?.lua;' .. package.path
local L, F = require('ns_lib'), require('np_complete_fast_lib')
local box, line, mid = F.box, F.line, F.mid

L.write('np-complete-fast-chain', 320, 164,
  'Three boxes in a row, A, B and C. An arrow f goes from A to B, and an arrow g from B to C. A long arrow below goes from A to C: first f, then g.',
  { box(8, 30, 60, 40), mid(38, 55, 'A'), box(130, 30, 60, 40), mid(160, 55, 'B'), box(252, 30, 60, 40), mid(282, 55, 'C'),
    line(72, 50, 126, 50), mid(99, 40, 'f'), line(194, 50, 248, 50), mid(221, 40, 'g'),
    mid(38, 20, 'any in NP'), mid(160, 20, 'NP-complete'), mid(282, 20, 'in NP'),
    '<g class="arrow"><path d="M38 76 V112 H282 V78"/><path d="' .. L.head(282, 78, 0, -1, 6) .. '"/></g>', mid(160, 132, 'first f, then g'),
    mid(160, 154, 'x becomes f(x), and then g(f(x))') },
  'The arrows show which questions are turned into which. A stands for every question in NP. All of them reach C by way of B. So C is NP-hard, and as it is in NP, it is NP-complete.')
