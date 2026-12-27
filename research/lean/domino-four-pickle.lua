local function idx_of(r, c, n) return r * n + c end

local function neighbors(idx, m, n)
  local r = math.floor(idx / n)
  local c = idx % n
  local out = {}
  if r > 0 then out[#out + 1] = idx - n end
  if r + 1 < m then out[#out + 1] = idx + n end
  if c > 0 then out[#out + 1] = idx - 1 end
  if c + 1 < n then out[#out + 1] = idx + 1 end
  return out
end

local function color(idx, n)
  return (math.floor(idx / n) + (idx % n)) % 2
end

local function tileable(m, n, alive)
  local adj = {}
  for idx = 0, m * n - 1 do
    if alive[idx] and color(idx, n) == 0 then
      adj[idx] = neighbors(idx, m, n)
    end
  end
  local dark, light = 0, 0
  for idx = 0, m * n - 1 do
    if alive[idx] then
      if color(idx, n) == 0 then dark = dark + 1 else light = light + 1 end
    end
  end
  if dark ~= light then return false end
  local match = {}
  local function augment(d, seen)
    for _, l in ipairs(adj[d]) do
      if alive[l] and not seen[l] then
        seen[l] = true
        if not match[l] or augment(match[l], seen) then
          match[l] = d
          return true
        end
      end
    end
    return false
  end
  for idx = 0, m * n - 1 do
    if alive[idx] and color(idx, n) == 0 then
      if not augment(idx, {}) then return false end
    end
  end
  return true
end

local function same_number(m, n, alive)
  local dark, light = 0, 0
  for idx = 0, m * n - 1 do
    if alive[idx] then
      if color(idx, n) == 0 then dark = dark + 1 else light = light + 1 end
    end
  end
  return dark == light
end

local function fresh(m, n)
  local alive = {}
  for idx = 0, m * n - 1 do alive[idx] = true end
  return alive
end

local function combos(total, k)
  local res = {}
  local cur = {}
  local function rec(start)
    if #cur == k then
      res[#res + 1] = { table.unpack(cur) }
      return
    end
    for i = start, total - (k - #cur) + 1 do
      cur[#cur + 1] = i
      rec(i + 1)
      cur[#cur] = nil
    end
  end
  rec(1)
  return res
end

local function check_first()
  local bad = 0
  local checked = 0
  for m = 2, 6 do
    for n = 2, 6 do
      for k = 0, 3 do
        for _, s in ipairs(combos(m * n, k)) do
          local alive = fresh(m, n)
          for _, i in ipairs(s) do alive[i - 1] = false end
          local cov = tileable(m, n, alive)
          local bal = same_number(m, n, alive)
          checked = checked + 1
          if cov ~= bal then
            bad = bad + 1
            if bad <= 10 then
              io.write(string.format("COUNTEREXAMPLE first: %dx%d S=", m, n))
              for _, i in ipairs(s) do
                io.write(string.format("(%d,%d)", math.floor((i - 1) / n), (i - 1) % n))
              end
              io.write(string.format(" covered=%s same=%s\n", tostring(cov), tostring(bal)))
            end
          end
        end
      end
    end
  end
  io.write(string.format("first conjunct: checked %d subsets, %d counterexamples\n", checked, bad))
  return bad
end

local function check_second()
  local bad = 0
  local checked = 0
  local four_witness = 0
  for m = 2, 6 do
    for n = 2, 6 do
      if (m * n) % 2 == 0 then
        local exists = false
        local witness = nil
        for _, s in ipairs(combos(m * n, 4)) do
          local alive = fresh(m, n)
          local bal_s = 0
          for _, i in ipairs(s) do
            alive[i - 1] = false
            if color(i - 1, n) == 0 then bal_s = bal_s + 1 end
          end
          local bal = same_number(m, n, alive)
          local cov = tileable(m, n, alive)
          checked = checked + 1
          if bal and not cov then
            exists = true
            witness = s
            if m * n == 4 then
              bad = bad + 1
              io.write(string.format("UNEXPECTED witness on 2x2\n"))
            end
            break
          end
        end
        if m * n ~= 4 then
          if exists then
            four_witness = four_witness + 1
          else
            bad = bad + 1
            io.write(string.format("COUNTEREXAMPLE second: %dx%d has no 4-square balanced non-coverable set\n", m, n))
          end
        end
      end
    end
  end
  io.write(string.format("second conjunct: checked %d 4-subsets, %d boards confirmed, %d errors\n", checked, four_witness, bad))
  return bad
end

local function check_link_four()
  local bad = 0
  for m = 2, 6 do
    for n = 2, 6 do
      if (m * n) % 2 == 0 and m * n ~= 4 then
        local s
        if n >= 3 then
          s = { idx_of(0, 1, n), idx_of(1, 0, n), idx_of(1, 1, n), idx_of(0, 2, n) }
        else
          s = { idx_of(0, 1, n), idx_of(1, 0, n), idx_of(1, 1, n), idx_of(2, 0, n) }
        end
        local alive = fresh(m, n)
        local dark_s, light_s, inside = 0, 0, true
        for _, i in ipairs(s) do
          if i >= m * n then inside = false end
          alive[i] = false
          if color(i, n) == 0 then dark_s = dark_s + 1 else light_s = light_s + 1 end
        end
        local ok = inside and dark_s == 2 and light_s == 2 and same_number(m, n, alive)
          and not tileable(m, n, alive)
          and alive[idx_of(0, 0, n)] and not alive[idx_of(0, 1, n)] and not alive[idx_of(1, 0, n)]
        if not ok then
          bad = bad + 1
          io.write(string.format("LINK.four construction fails on %dx%d\n", m, n))
        end
      end
    end
  end
  io.write(string.format("Link.four construction: %d errors\n", bad))
  return bad
end

local function check_odd()
  local bad = 0
  local checked = 0
  for m = 2, 6 do
    for n = 2, 6 do
      if (m * n) % 2 == 1 then
        for _, s in ipairs(combos(m * n, 4)) do
          local alive = fresh(m, n)
          for _, i in ipairs(s) do alive[i - 1] = false end
          checked = checked + 1
          if same_number(m, n, alive) then
            bad = bad + 1
            io.write(string.format("ODD BALANCED: %dx%d\n", m, n))
          end
        end
      end
    end
  end
  io.write(string.format("odd boards: checked %d 4-subsets, %d balanced (expected 0)\n", checked, bad))
  return bad
end

local b1 = check_first()
local b2 = check_second()
local b3 = check_link_four()
local b4 = check_odd()
if b1 + b2 + b3 + b4 == 0 then
  io.write("ALL CLEAN\n")
end
