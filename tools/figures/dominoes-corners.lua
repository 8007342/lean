-- Writes lean/figures/dominoes-corners.html; the drawing is in dominoes_lib.lua. Run from the repository root: lua tools/figures/dominoes-corners.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('dominoes_lib')('dominoes-corners')
