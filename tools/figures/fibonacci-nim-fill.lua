-- Writes lean/figures/fibonacci-nim-fill.html; the drawing is in nim_lib.lua. Run from the repository root: lua tools/figures/fibonacci-nim-fill.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('nim_lib')('fibonacci-nim-fill')
