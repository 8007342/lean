-- Writes lean/figures/kings-three.html; the drawing is in kings_lib.lua. Run from the repository root: lua tools/figures/kings-three.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('kings_lib')('kings-three')
