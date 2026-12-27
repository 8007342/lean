-- Writes lean/figures/bricks-turns.html; the drawing is in bricks_lib.lua. Run from the repository root: lua tools/figures/bricks-turns.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('bricks_lib')('bricks-turns')
