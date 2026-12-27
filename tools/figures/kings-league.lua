-- Writes lean/figures/kings-league.html; the drawing is in kings_lib.lua. Run from the repository root: lua tools/figures/kings-league.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('kings_lib')('kings-league')
