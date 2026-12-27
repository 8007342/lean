-- Writes lean/figures/bricks-plane.html; the drawing is in bricks_lib.lua. Run from the repository root: lua tools/figures/bricks-plane.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('bricks_lib')('bricks-plane')
