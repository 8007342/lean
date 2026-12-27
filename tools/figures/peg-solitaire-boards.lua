-- Writes lean/figures/peg-solitaire-boards.html; the drawing is in solitaire_lib.lua. Run from the repository root: lua tools/figures/peg-solitaire-boards.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('solitaire_lib')('peg-solitaire-boards')
