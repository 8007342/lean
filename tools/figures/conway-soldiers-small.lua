-- Writes lean/figures/conway-soldiers-small.html; the drawing is in soldiers_lib.lua. Run from the repository root: lua tools/figures/conway-soldiers-small.lua
package.path = 'tools/figures/?.lua;' .. package.path
require('soldiers_lib')('conway-soldiers-small')
