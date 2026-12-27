-- Writes lean/figures/kings-next.html; the drawing is in kings_lib.lua. Run from the repository root: lua tools/figures/kings-next.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('kings_lib')('kings-next')
