-- Writes lean/figures/bricks-cube.html; the drawing is in bricks_lib.lua. Run from the repository root: lua tools/figures/bricks-cube.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('bricks_lib')('bricks-cube')
