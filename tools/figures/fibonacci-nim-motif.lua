-- Writes lean/motifs/coins-split.svg; the drawing is in nim_lib.lua. Run from the repository root: lua tools/figures/fibonacci-nim-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('nim_lib')('coins-split')
