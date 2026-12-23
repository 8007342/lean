-- How sure are the search numbers? Reads mathlibqr-ranks.tsv (one line per question) and prints JSON.
--   lua tools/embed-test/stats.lua [file]
-- Counts, recall in the first ten, nDCG@10 for one right answer, 95 % intervals, and the paired comparison of two searches.
-- The questions come in groups of up to six about one declaration, so they are not independent. The intervals therefore
-- draw declarations, not questions (percentile bootstrap, 10,000 draws, fixed seed). McNemar's exact test is given too,
-- on questions, as most papers do; beside it a sign-flip test that swaps the two searches for a whole declaration at a time.
local here = arg[0]:match("^(.*)/[^/]+$") or "."
local rows, groups, shared = {}, {}, {}
local head
for l in io.lines(arg[1] or here .. "/mathlibqr-ranks.tsv") do
  if l:sub(1, 1) ~= "#" then
    local f = {}
    for x in l:gmatch("[^\t]+") do f[#f + 1] = x end
    if not head then head = f else
      local r = {}
      for i, k in ipairs(head) do r[k] = f[i] end
      rows[#rows + 1] = r
      if r.shared == "1" then shared[#shared + 1] = r end
    end
  end
end
local DRAWS = 10000
local function group(set)
  local by, out = {}, {}
  for _, r in ipairs(set) do
    if not by[r.declaration] then by[r.declaration] = {}; out[#out + 1] = by[r.declaration] end
    table.insert(by[r.declaration], r)
  end
  return out
end
local function top(k) return function(r, c) local n = tonumber(r[c]); return n and n <= k and 1 or 0 end end
local function ndcg(r, c) local n = tonumber(r[c]); return n and n <= 10 and math.log(2) / math.log(1 + n) or 0 end
local function mean(set, f) local s = 0; for _, r in ipairs(set) do s = s + f(r) end; return s / #set end
-- 95 % interval of a mean, drawing declarations.
local function interval(gs, f)
  math.randomseed(1)
  local sum, n, out = {}, {}, {}
  for i, g in ipairs(gs) do sum[i], n[i] = 0, #g; for _, r in ipairs(g) do sum[i] = sum[i] + f(r) end end
  for d = 1, DRAWS do
    local s, c = 0, 0
    for _ = 1, #gs do local i = math.random(#gs); s = s + sum[i]; c = c + n[i] end
    out[d] = s / c
  end
  table.sort(out)
  return out[math.floor(DRAWS * .025)], out[math.ceil(DRAWS * .975)]
end
-- Exact two-sided McNemar: only the questions that exactly one search answers count.
local function mcnemar(b, c)
  local n, k = b + c, math.min(b, c)
  local p, term = 0, -n * math.log(2)
  for i = 0, k do p = p + math.exp(term); term = term + math.log((n - i) / (i + 1)) end
  return math.min(1, 2 * p)
end
local function flip(gs, f)
  math.randomseed(2)
  local d, total, hits = {}, 0, 0
  for i, g in ipairs(gs) do d[i] = 0; for _, r in ipairs(g) do d[i] = d[i] + f(r) end; total = total + d[i] end
  for _ = 1, DRAWS do
    local s = 0
    for i = 1, #d do s = s + (math.random(2) == 1 and d[i] or -d[i]) end
    if math.abs(s) >= math.abs(total) - 1e-9 then hits = hits + 1 end
  end
  return (hits + 1) / (DRAWS + 1)
end
local out = {}
local function say(s, ...) out[#out + 1] = s:format(...) end
local function p(x) return x < 1e-3 and ("%.1e"):format(x) or ("%.3f"):format(x) end
say("{")
for si, s in ipairs({ { "all", rows }, { "shared", shared } }) do
  local gs = group(s[2])
  say('  "%s": {"questions": %d, "declarations": %d, "search": {', s[1], #s[2], #gs)
  local cols = { "first", "both", "first_raw", "lf_raw", "fused_raw" }
  for i, c in ipairs(cols) do
    local refused = 0
    for _, r in ipairs(s[2]) do if r[c] == "refused" then refused = refused + 1 end end
    local t = {}
    for _, m in ipairs({ { "first", top(1) }, { "top10", top(10) }, { "ndcg10", ndcg } }) do
      local f = function(r) return m[2](r, c) end
      local lo, hi = interval(gs, f)
      t[#t + 1] = ('"%s": [%.4f, %.4f, %.4f]'):format(m[1], mean(s[2], f), lo, hi)
    end
    local n1, n10 = 0, 0
    for _, r in ipairs(s[2]) do n1 = n1 + top(1)(r, c); n10 = n10 + top(10)(r, c) end
    say('    "%s": {"n1": %d, "n10": %d, "refused": %d, %s}%s', c, n1, n10, refused, table.concat(t, ", "), i < #cols and "," or "")
  end
  say('  }, "paired": {')
  local pairs_ = { { "first", "both" }, { "first_raw", "lf_raw" }, { "first_raw", "fused_raw" }, { "lf_raw", "fused_raw" } }
  for i, q in ipairs(pairs_) do
    local t = {}
    for _, m in ipairs({ { "first", 1 }, { "top10", 10 } }) do
      local f = function(r) return top(m[2])(r, q[2]) - top(m[2])(r, q[1]) end
      local b, c = 0, 0
      for _, r in ipairs(s[2]) do local d = f(r); if d > 0 then b = b + 1 elseif d < 0 then c = c + 1 end end
      local lo, hi = interval(gs, f)
      t[#t + 1] = ('"%s": {"gained": %d, "lost": %d, "difference": [%.4f, %.4f, %.4f], "mcnemar": %s, "flip": %s}')
        :format(m[1], b, c, mean(s[2], f), lo, hi, p(mcnemar(b, c)), p(flip(gs, f)))
    end
    say('    "%s-%s": {%s}%s', q[1], q[2], table.concat(t, ", "), i < #pairs_ and "," or "")
  end
  say("  }}%s", si == 1 and "," or "")
end
say("}")
print(table.concat(out, "\n"))
