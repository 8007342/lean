-- Writes lean/motifs/domino-corner.svg; the drawing is in dominoes_lib.lua. Run from the repository root: lua tools/figures/dominoes-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('dominoes_lib')('domino-corner')
