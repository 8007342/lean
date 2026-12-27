-- Writes lean/figures/bricks-harmonic.html; the drawing is in bricks_lib.lua. Run from the repository root: lua tools/figures/bricks-harmonic.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('bricks_lib')('bricks-harmonic')
