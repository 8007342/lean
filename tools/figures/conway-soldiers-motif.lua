-- Writes lean/motifs/peg-army.svg; the drawing is in soldiers_lib.lua. Run from the repository root: lua tools/figures/conway-soldiers-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('soldiers_lib')('peg-army')
