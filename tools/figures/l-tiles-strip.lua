-- Writes lean/figures/l-tiles-strip.html; the drawing is in ltiles_lib.lua. Run from the repository root: lua tools/figures/l-tiles-strip.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('ltiles_lib')('l-tiles-strip')
