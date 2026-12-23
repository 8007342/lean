-- Small helpers shared by the Navier-Stokes figure scripts (tools/figures/ns-*.lua).
-- Each script computes its curves from the mathematics and calls these only to write SVG.
-- Run a script from the repository root: lua tools/figures/<name>.lua
local M = {}

-- A number with at most `d` decimals, without trailing zeros, for SVG coordinates.
function M.n(x, d)
  local s = string.format('%.' .. (d or 1) .. 'f', x)
  s = s:gsub('(%..-)0+$', '%1'):gsub('%.$', '')
  if s == '-0' then s = '0' end
  return s
end

-- A map from a box of the plane of the mathematics to a box of the picture (y grows upwards in the mathematics).
function M.frame(x0, x1, y0, y1, X0, X1, Y0, Y1)
  return function(x, y)
    return X0 + (x - x0) / (x1 - x0) * (X1 - X0), Y1 - (y - y0) / (y1 - y0) * (Y1 - Y0)
  end
end

-- A path through points {{x, y}, ...} given in picture coordinates.
function M.path(pts, close)
  local t = {}
  for i, p in ipairs(pts) do t[#t + 1] = (i == 1 and 'M' or 'L') .. M.n(p[1]) .. ' ' .. M.n(p[2]) end
  return table.concat(t, ' ') .. (close and ' Z' or '')
end

-- A small open arrowhead at (x, y) pointing in the direction (dx, dy).
function M.head(x, y, dx, dy, s)
  s = s or 6
  local l = math.sqrt(dx * dx + dy * dy)
  dx, dy = dx / l, dy / l
  local px, py = -dy, dx
  return M.path({ { x - s * dx + s * 0.6 * px, y - s * dy + s * 0.6 * py }, { x, y },
    { x - s * dx - s * 0.6 * px, y - s * dy - s * 0.6 * py } })
end

function M.esc(s) return (s:gsub('&', '&amp;'):gsub('<', '&lt;'):gsub('>', '&gt;'):gsub('"', '&quot;')) end

function M.text(x, y, s, anchor)
  return string.format('<text x="%s" y="%s"%s>%s</text>', M.n(x), M.n(y),
    anchor and (' text-anchor="' .. anchor .. '"') or '', M.esc(s))
end

-- Simpson's rule for the integral of f over [a, b] with n (even) pieces.
function M.simpson(f, a, b, n)
  n = n or 2000
  local h, s = (b - a) / n, f(a) + f(b)
  for i = 1, n - 1 do s = s + (i % 2 == 1 and 4 or 2) * f(a + i * h) end
  return s * h / 3
end

-- One step of the classical Runge-Kutta method for y' = f(t, y), y a number.
function M.rk4(f, t, y, h)
  local k1 = f(t, y)
  local k2 = f(t + h / 2, y + h / 2 * k1)
  local k3 = f(t + h / 2, y + h / 2 * k2)
  local k4 = f(t + h, y + h * k3)
  return y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
end

-- Marching squares: the segments of the level set g = level on a grid over [x0,x1] x [y0,y1].
-- Returns a list of segments {{x, y}, {x, y}} in the coordinates of the mathematics.
function M.contour(g, x0, x1, y0, y1, nx, ny, level)
  level = level or 0
  local v = {}
  for i = 0, nx do
    v[i] = {}
    for j = 0, ny do v[i][j] = g(x0 + (x1 - x0) * i / nx, y0 + (y1 - y0) * j / ny) - level end
  end
  local segs = {}
  local function at(i, j, a, b, va, vb)
    -- the point between grid corners a and b (each {i, j}) where the value crosses 0
    local s = va / (va - vb)
    local gi = a[1] + s * (b[1] - a[1])
    local gj = a[2] + s * (b[2] - a[2])
    return { x0 + (x1 - x0) * gi / nx, y0 + (y1 - y0) * gj / ny }
  end
  for i = 0, nx - 1 do
    for j = 0, ny - 1 do
      local c = { { i, j }, { i + 1, j }, { i + 1, j + 1 }, { i, j + 1 } }
      local val = { v[i][j], v[i + 1][j], v[i + 1][j + 1], v[i][j + 1] }
      local pts = {}
      for e = 1, 4 do
        local a, b = e, e % 4 + 1
        if (val[a] < 0) ~= (val[b] < 0) then pts[#pts + 1] = at(i, j, c[a], c[b], val[a], val[b]) end
      end
      if #pts == 2 then segs[#segs + 1] = pts
      elseif #pts == 4 then segs[#segs + 1] = { pts[1], pts[2] }; segs[#segs + 1] = { pts[3], pts[4] } end
    end
  end
  return segs
end

-- Segments as one path, mapped by `to` into the picture.
function M.segpath(segs, to)
  local t = {}
  for _, s in ipairs(segs) do
    local ax, ay = to(s[1][1], s[1][2])
    local bx, by = to(s[2][1], s[2][2])
    t[#t + 1] = 'M' .. M.n(ax) .. ' ' .. M.n(ay) .. ' L' .. M.n(bx) .. ' ' .. M.n(by)
  end
  return table.concat(t, ' ')
end

-- Write lean/figures/<name>.html: one <figure> with a spoken label and a caption.
function M.write(name, w, h, label, body, caption)
  local s = string.format('<figure><svg viewBox="0 0 %d %d" role="img" aria-label="%s">\n%s</svg>\n<figcaption>%s</figcaption></figure>\n',
    w, h, M.esc(label), table.concat(body, '\n') .. '\n', M.esc(caption))
  assert(not s:find('href=') and not s:lower():find('<script'), name .. ': no links or scripts')
  local f = assert(io.open('lean/figures/' .. name .. '.html', 'w'))
  f:write(s)
  f:close()
  print('wrote lean/figures/' .. name .. '.html')
end

return M
