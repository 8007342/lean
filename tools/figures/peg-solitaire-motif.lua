-- Writes lean/motifs/peg-solitaire-cross.svg; the drawing is in solitaire_lib.lua. Run from the repository root: lua tools/figures/peg-solitaire-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('solitaire_lib')('peg-solitaire-cross')
