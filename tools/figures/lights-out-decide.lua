-- Writes lean/figures/lights-out-decide.html; the drawing is in lamps_lib.lua. Run from the repository root: lua tools/figures/lights-out-decide.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('lamps_lib')('lights-out-decide')
