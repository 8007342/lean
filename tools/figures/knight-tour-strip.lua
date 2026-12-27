-- Writes lean/figures/knight-tour-strip.html; the drawing is in knight_lib.lua. Run from the repository root: lua tools/figures/knight-tour-strip.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('knight_lib')('knight-tour-strip')
