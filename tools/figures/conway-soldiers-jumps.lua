-- Writes lean/figures/conway-soldiers-jumps.html; the drawing is in soldiers_lib.lua. Run from the repository root: lua tools/figures/conway-soldiers-jumps.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('soldiers_lib')('conway-soldiers-jumps')
