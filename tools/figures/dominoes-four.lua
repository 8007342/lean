-- Writes lean/figures/dominoes-four.html; the drawing is in dominoes_lib.lua. Run from the repository root: lua tools/figures/dominoes-four.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('dominoes_lib')('dominoes-four')
