-- Writes lean/figures/lights-out-order.html; the drawing is in lamps_lib.lua. Run from the repository root: lua tools/figures/lights-out-order.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('lamps_lib')('lights-out-order')
