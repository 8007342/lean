-- Writes lean/motifs/brick-strips.svg; the drawing is in bricks_lib.lua. Run from the repository root: lua tools/figures/bricks-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('bricks_lib')('brick-strips')
