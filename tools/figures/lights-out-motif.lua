-- Writes lean/motifs/lamp-cross.svg; the drawing is in lamps_lib.lua. Run from the repository root: lua tools/figures/lights-out-motif.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('lamps_lib')('lamp-cross')
