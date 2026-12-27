-- Writes lean/figures/knight-tour-six.html; the drawing is in knight_lib.lua. Run from the repository root: lua tools/figures/knight-tour-six.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('knight_lib')('knight-tour-six')
