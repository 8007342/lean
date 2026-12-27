-- Writes lean/figures/bricks-colours.html; the drawing is in bricks_lib.lua. Run from the repository root: lua tools/figures/bricks-colours.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('bricks_lib')('bricks-colours')
