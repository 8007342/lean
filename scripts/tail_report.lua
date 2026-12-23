-- What the long tail costs and gives, from the telemetry of the search service, and which entries the rule in
-- plan/long-tail.md would archive. It only prints: a person or an agent writes lean/Tail/archived.txt.
--
--   lua scripts/tail_report.lua [<lemma-finder binary>] [<telemetry folder>]
local home = os.getenv("HOME")
local bin = arg[1] or home .. "/.cache/tillandsias-project/cargo/target/release/lemma-finder"
local folder = arg[2] or home .. "/.cache/tillandsias-project/telemetry"
local MIN_AGE, MIN_SEARCHES, MAX_NOISE, MAX_US = 180, 1000, 0.10, 5000

local function quote(s) return "'" .. s:gsub("'", "'\\''") .. "'" end
local function median(t) table.sort(t); return t[(#t + 1) // 2] or 0 end

local entries, by_id = {}, {}
local p = assert(io.popen(quote(bin) .. " own ids"))
for l in p:lines() do
  local id, age, state, archived, module, name = l:match("^(%x+)\t(%d+)\t(%S+)\t(%S+)\t(%S+)\t(.+)$")
  if id then
    local e = { id = id, age = tonumber(age), state = state, archived = archived == "archived", module = module, name = name, shown = 0 }
    entries[#entries + 1], by_id[id] = e, e
  end
end
if not p:close() or #entries == 0 then io.stderr:write("no entries: run `lemma-finder own` first\n"); os.exit(1) end

local searches, answered, noisy, own_us = 0, 0, 0, {}
local since = os.time() - MIN_AGE * 86400
local files = assert(io.popen("ls " .. quote(folder) .. "/spans-*.jsonl 2>/dev/null"))
for path in files:lines() do
  local day = tonumber(path:match("spans%-(%d+)%.jsonl$"))
  for l in (day and day * 86400 >= since) and io.lines(path) or function() end do
    local us = l:match('"own%.us","value":{"intValue":"(%d+)"')
    if us then
      searches = searches + 1
      own_us[#own_us + 1] = tonumber(us)
      local ids = l:match('"own%.ids","value":{"stringValue":"([%x,]+)"')
      if not l:find('"no-confident-hit"', 1, true) then
        answered = answered + 1
        if ids then noisy = noisy + 1 end
      end
      for id in (ids or ""):gmatch("%x+") do
        if by_id[id] then by_id[id].shown = by_id[id].shown + 1 end
      end
    end
  end
end
files:close()

local tail = {}
for _, e in ipairs(entries) do if e.module:match("^Tail%.") then tail[#tail + 1] = e end end
local noise = answered > 0 and noisy / answered or 0
local time = median(own_us)
print(("%d entries, %d of them in the tail; %d searches in the last %d days"):format(#entries, #tail, searches, MIN_AGE))
print(("own entries beside a Mathlib answer: %.1f %% of the answers (limit %.0f %%)"):format(100 * noise, 100 * MAX_NOISE))
print(("time for own entries, median: %d us (limit %d us)"):format(time, MAX_US))
if searches < MIN_SEARCHES then print("verdict: too few searches to archive anything"); return end
if noise <= MAX_NOISE and time <= MAX_US then print("verdict: the tail costs too little to archive anything"); return end
print("verdict: over a limit. Tail entries old enough that no search has shown, oldest first:")
table.sort(tail, function(a, b) if a.age ~= b.age then return a.age > b.age end return a.name < b.name end)
for _, e in ipairs(tail) do
  if e.age >= MIN_AGE and e.shown == 0 and not e.archived then print(("%5d days  %-10s %s"):format(e.age, e.state, e.name)) end
end
