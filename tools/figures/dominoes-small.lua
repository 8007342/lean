-- Writes lean/figures/dominoes-small.html; the drawing is in dominoes_lib.lua. Run from the repository root: lua tools/figures/dominoes-small.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('dominoes_lib')('dominoes-small')
