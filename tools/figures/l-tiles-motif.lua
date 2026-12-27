-- Writes lean/motifs/l-tiles-turning.svg; the drawing is in ltiles_lib.lua. Run from the repository root: lua tools/figures/l-tiles-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('ltiles_lib')('l-tiles-turning')
