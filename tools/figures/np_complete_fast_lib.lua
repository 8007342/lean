-- Boxes, arrows and dots for the four figures of lean/explain/np-complete-fast.md.
local L = require('ns_lib')
local M = {}
function M.box(x, y, w, h, dashed) return ('<g class="arrow%s"><path d="M%d %d h%d v%d h-%d Z"/></g>'):format(dashed and ' dashed' or '', x, y, w, h, w) end
function M.line(x1, y1, x2, y2, dashed)
  return ('<g class="arrow%s"><path d="M%d %d L%d %d"/></g><g class="arrow"><path d="%s"/></g>'):format(dashed and ' dashed' or '', x1, y1, x2, y2, L.head(x2, y2, x2 - x1, y2 - y1, 6))
end
function M.dot(x, y) return ('<g class="dot"><circle cx="%d" cy="%d" r="5"/></g>'):format(x, y) end
function M.mid(x, y, s) return L.text(x, y, s, 'middle') end
return M
