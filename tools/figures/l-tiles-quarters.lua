-- Writes lean/figures/l-tiles-quarters.html; the drawing is in ltiles_lib.lua. Run from the repository root: lua tools/figures/l-tiles-quarters.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('ltiles_lib')('l-tiles-quarters')
