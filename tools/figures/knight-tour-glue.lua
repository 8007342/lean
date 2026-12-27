-- Writes lean/figures/knight-tour-glue.html; the drawing is in knight_lib.lua. Run from the repository root: lua tools/figures/knight-tour-glue.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('knight_lib')('knight-tour-glue')
