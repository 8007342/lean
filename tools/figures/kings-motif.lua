-- Writes lean/motifs/league-arrows.svg; the drawing is in kings_lib.lua. Run from the repository root: lua tools/figures/kings-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('kings_lib')('league-arrows')
