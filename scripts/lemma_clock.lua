#!/usr/bin/env lua
-- Where the time of a run went, from the telemetry of `lemma-finder serve`.
--
--   lua scripts/lemma_clock.lua <run> [<run> ...]     runs are the first part of a check's label, `run/lemma`
--
-- For each lemma: checks, Lean time, checks with errors, and the time between its checks. That gap is the time in
-- which nobody used Lean for this run: writing, reading, planning or being blocked. Spans have no more than that.
-- A line that does not parse is counted and skipped: files from before 2026-12-22 hold garbled ones.
local want = {}
for _, r in ipairs(arg) do want[r] = true end
if not next(want) then io.stderr:write("usage: lemma_clock.lua <run> [<run> ...]\n"); os.exit(2) end

local DIR = os.getenv("TELEMETRY_DIR") or ((os.getenv("HOME") or "") .. "/.cache/tillandsias-project/telemetry")
local files = io.popen("ls '" .. DIR .. "'/spans-*.jsonl 2>/dev/null")
local spans, bad = {}, 0
local function attr(line, key, kind)
  return line:match('"key":"' .. key:gsub("%.", "%%.") .. '","value":{"' .. kind .. '":"?([^"}]*)"?}')
end
for path in files:lines() do
  for line in io.lines(path) do
    local t0, t1 = line:match('"startTimeUnixNano":"(%d+)"'), line:match('"endTimeUnixNano":"(%d+)"')
    if not (t0 and t1 and line:match("^{.*}$")) then bad = bad + 1
    elseif line:find("lemma-finder.check", 1, true) then
      local run, lemma = (attr(line, "check.label", "stringValue") or ""):match("^([^/]+)/(.+)$")
      if want[run] then
        spans[#spans + 1] = { t0 = tonumber(t0) / 1e9, t1 = tonumber(t1) / 1e9, run = run, lemma = lemma,
          errors = tonumber(attr(line, "check.errors", "intValue") or "0"),
          wait = tonumber(attr(line, "lean.wait_us", "intValue") or "0") / 1e6,
          shared = tonumber(attr(line, "lean.shared_pct", "intValue") or "0") }
      end
    end
  end
end
files:close()
table.sort(spans, function(a, b) return a.t0 < b.t0 end)
if #spans == 0 then print("no labelled checks for these runs"); os.exit(1) end

local by, order, lean, wait, gap, busy = {}, {}, 0, 0, 0, spans[1].t0
for _, s in ipairs(spans) do
  local key = s.run .. "/" .. s.lemma
  local l = by[key]
  if not l then l = { n = 0, red = 0, lean = 0, shared = 0 }; by[key] = l; order[#order + 1] = key end
  l.n, l.lean, l.shared = l.n + 1, l.lean + s.t1 - s.t0, l.shared + s.shared
  if s.errors > 0 then l.red = l.red + 1 end
  l.green = l.green or (s.errors == 0 and s.t1) or nil
  lean, wait = lean + s.t1 - s.t0, wait + s.wait
  if s.t0 > busy then gap = gap + s.t0 - busy end
  busy = math.max(busy, s.t1)
end
print(("%-40s %6s %6s %8s %7s"):format("lemma", "checks", "failed", "Lean s", "shared"))
for _, key in ipairs(order) do
  local l = by[key]
  print(("%-40s %6d %6d %8.2f %6d%%"):format(key, l.n, l.red, l.lean, l.shared // l.n))
end
local all = busy - spans[1].t0
print(("\nfirst to last check %.0f s: Lean %.1f s (of it %.1f s waiting for a free Lean), between checks %.0f s (%.0f %%)")
  :format(all, lean, wait, gap, all > 0 and 100 * gap / all or 0))
if bad > 0 then print(bad .. " garbled lines skipped") end
