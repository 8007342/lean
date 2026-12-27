-- Writes lean/figures/peg-solitaire-sixteen.html; the drawing is in solitaire_lib.lua. Run from the repository root: lua tools/figures/peg-solitaire-sixteen.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('solitaire_lib')('peg-solitaire-sixteen')
