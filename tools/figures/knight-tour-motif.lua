-- Writes lean/motifs/knight-loop.svg; the drawing is in knight_lib.lua. Run from the repository root: lua tools/figures/knight-tour-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('knight_lib')('knight-loop')
