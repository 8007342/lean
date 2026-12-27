-- Writes lean/figures/peg-solitaire-colours.html; the drawing is in solitaire_lib.lua. Run from the repository root: lua tools/figures/peg-solitaire-colours.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('solitaire_lib')('peg-solitaire-colours')
