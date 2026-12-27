-- Writes lean/figures/fibonacci-nim-gap.html; the drawing is in nim_lib.lua. Run from the repository root: lua tools/figures/fibonacci-nim-gap.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('nim_lib')('fibonacci-nim-gap')
