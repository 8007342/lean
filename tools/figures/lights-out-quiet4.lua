-- Writes lean/figures/lights-out-quiet4.html; the drawing is in lamps_lib.lua. Run from the repository root: lua tools/figures/lights-out-quiet4.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('lamps_lib')('lights-out-quiet4')
