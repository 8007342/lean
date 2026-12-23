#!/usr/bin/env lua
-- What is slow? Reads the OpenTelemetry spans of the forge and ranks where the time went.
--
--   lua scripts/bottleneck.lua          the last run of scripts/check_proofs.lua, call by call, the warm Lean, and the
--                                       writers (from what scripts/writer_clock.lua --save has stored)
--   lua scripts/bottleneck.lua 5        the last 5 runs of the checker
--
-- "busy" adds up the calls; "wall" is the time that passed. busy / wall says how many calls ran at once on average.
-- For the writing of proofs (one run of checks against the time between them) use scripts/lemma_clock.lua.
local DIR = os.getenv("TELEMETRY_DIR") or ((os.getenv("HOME") or "") .. "/.cache/tillandsias-project/telemetry")
local show = math.tointeger(tonumber(arg[1] or "1")) or 1
local JQ = [[fromjson? | .resourceSpans[].scopeSpans[].spans[] | (.attributes | map({(.key): (.value | to_entries[0].value)}) | add // {}) as $a
| [.name, .traceId, .startTimeUnixNano, .endTimeUnixNano, $a["check.module"] // $a["check.mode"] // "-",
   $a["check.replayed_modules"] // "-", $a["busy.retries"] // "0", $a["lean.wait_us"] // "0", $a["exit"] // "0",
   $a["compare.count"] // "0", $a["compare.disagree"] // "0", $a["compare.missing"] // "0", $a["second.wait_us"] // "-", ($a["second.failed"] // false | tostring)] | @tsv]]
local p = io.popen("cat '" .. DIR .. "'/spans-*.jsonl | jq -Rr '" .. JQ .. "'")
local runs, order, warm = {}, {}, {}
local second = { all = {}, failed = 0 }
local cmp = { runs = 0, count = 0, disagree = 0, missing = 0 }
for line in p:lines() do
  local c = {}
  for x in (line .. "\t"):gmatch("([^\t]*)\t") do c[#c + 1] = x end
  local s = { name = c[1], t0 = tonumber(c[3]) / 1e9, t1 = tonumber(c[4]) / 1e9, what = c[5], modules = c[6],
    retries = tonumber(c[7]), wait = tonumber(c[8]) / 1e6, exit = c[9] }
  s.s = s.t1 - s.t0
  if s.name == "check.compare" then
    cmp.runs, cmp.count = cmp.runs + 1, cmp.count + tonumber(c[10])
    cmp.disagree, cmp.missing = cmp.disagree + tonumber(c[11]), cmp.missing + tonumber(c[12])
  elseif s.name:match("^check%.") then
    local r = runs[c[2]]
    if not r then r = { calls = {} }; runs[c[2]] = r; order[#order + 1] = r end
    if s.name == "check.run" then r.root = s else r.calls[#r.calls + 1] = s end
  else
    local w = warm[s.name] or { n = 0, s = 0, wait = 0, all = {} }
    warm[s.name] = w
    w.n, w.s, w.wait, w.all[#w.all + 1] = w.n + 1, w.s + s.s, w.wait + s.wait, s.s
    if tonumber(c[13]) then second.all[#second.all + 1] = tonumber(c[13]) / 1e6 end
    if c[14] == "true" then second.failed = second.failed + 1 end
  end
end
p:close()
print("The warm Lean and the search, all days")
for _, name in ipairs({ "lean.warm", "lemma-finder.check", "lemma-finder.search" }) do
  local w = warm[name]
  if w then
    table.sort(w.all)
    print(("  %-22s %6d calls %8.1f s   median %7.3f s   9 of 10 under %7.3f s   waiting for a free Lean %.1f s")
      :format(name, w.n, w.s, w.all[(w.n + 1) // 2], w.all[math.max(1, w.n * 9 // 10)], w.wait))
  end
end
if #second.all > 0 then
  table.sort(second.all)
  local n = #second.all
  print(("  second search layer: %d questions waited for it, median %.3f s, 9 of 10 under %.3f s; it did not answer %d")
    :format(n, second.all[(n + 1) // 2], second.all[math.max(1, n * 9 // 10)], second.failed))
end
print(("\nFast replay against leanchecker, all days: %d verdicts compared in %d runs, %d disagreements, %d not compared%s")
  :format(cmp.count, cmp.runs, cmp.disagree, cmp.missing, cmp.disagree > 0 and "   <-- release nothing until this is understood" or ""))
do
  local all, rows = 0, {}
  for _, k in ipairs({ "think", "write", "lean", "search", "files", "other" }) do
    local w = warm["writer." .. k]
    if w then all = all + w.s; rows[#rows + 1] = { k, w } end
  end
  table.sort(rows, function(a, b) return a[2].s > b[2].s end)
  if all > 0 then print(("\nThe writers, all days: %.0f s of work"):format(all)) end
  for _, r in ipairs(rows) do print(("  %-7s %7.0f s  %3.0f %%  %5d steps"):format(r[1], r[2].s, 100 * r[2].s / all, r[2].n)) end
end
for i = math.max(1, #order - show + 1), #order do
  local r = order[i]
  print(("\ncheck_proofs, %s%s"):format(r.root and r.root.what or "?", r.root and (", wall %.1f s"):format(r.root.s) or " (did not finish)"))
  local stages, names = {}, {}
  for _, s in ipairs(r.calls) do
    local g = stages[s.name]
    if not g then g = { n = 0, busy = 0, t0 = s.t0, t1 = s.t1, retries = 0 }; stages[s.name] = g; names[#names + 1] = s.name end
    g.n, g.busy, g.t0, g.t1, g.retries = g.n + 1, g.busy + s.s, math.min(g.t0, s.t0), math.max(g.t1, s.t1), g.retries + s.retries
  end
  table.sort(names, function(a, b) return stages[a].t1 - stages[a].t0 > stages[b].t1 - stages[b].t0 end)
  for _, n in ipairs(names) do
    local g = stages[n]
    local wall = g.t1 - g.t0
    print(("  %-16s wall %6.1f s   %3d calls, busy %6.1f s, %.1f at once%s"):format(n, wall, g.n, g.busy, g.busy / math.max(wall, 1e-3),
      g.retries > 0 and (", %d waits for memory"):format(g.retries) or ""))
  end
  table.sort(r.calls, function(a, b) return a.s > b.s end)
  print("  slowest calls:")
  for j = 1, math.min(8, #r.calls) do
    local s = r.calls[j]
    print(("    %6.1f s  %-16s %-46s %s"):format(s.s, s.name, s.what, s.modules ~= "-" and s.modules .. " modules" or ""))
  end
end
