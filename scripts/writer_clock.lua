#!/usr/bin/env lua
-- Where a writer's time goes: thinking, writing, Lean, search, other commands, or waiting for a person.
--
--   lua scripts/writer_clock.lua            every agent of the newest Claude Code session
--   lua scripts/writer_clock.lua <file>...  these transcripts (.jsonl)
--   lua scripts/writer_clock.lua --save     also append the new steps to the telemetry; run it before a restart, which
--                                           deletes the transcripts
--   lua scripts/writer_clock.lua self-test
--
-- Reads Claude Code's own transcripts. It keeps counts, times and the name of a checked file only: never a prompt,
-- a command, an answer or a proof. Each step ends with one line of the transcript and lasts since the line before it:
--   think   up to the end of the model's thinking; reading the context and the network are in it
--   write   text or a tool call being written (also the wait before it, when the model did not think first)
--   lean, search, files, other   a tool ran; with several at once, the time until the next one ended
--   person  until a person or a notice spoke
local HOME = os.getenv("HOME") or ""
local TELEMETRY = os.getenv("TELEMETRY_DIR") or (HOME .. "/.cache/tillandsias-project/telemetry")
local function q(s) return "'" .. s:gsub("'", "'\\''") .. "'" end

local JQ = [==[
def ms: (sub("\\.[0-9]+Z$"; "Z") | fromdate) * 1000 + ((capture("\\.(?<f>[0-9]{3})") | .f | tonumber) // 0);
def txt: if type == "string" then . elif type == "array" then ([.[] | .text? // ""] | join("\n")) else "" end;
def cmd: (.input.command? // "") | if type == "array" then join(" ") else tostring end;
def kind: cmd as $c
  | if (.name | startswith("mcp__lean__")) or ($c | test("warm_check|check_proofs|lake (env|build|exe)|lemma-finder check")) then "lean"
    elif ($c | test("find_lemma|lemma-finder (ask|search)|\"kind\":\"search\"")) or (.name | test("experts_retrieve")) then "search"
    elif (.name | test("^(Read|Edit|Write|NotebookEdit)$")) then "files" else "other" end;
def lbl: cmd | (capture("warm_check\\.lua +(?<r>[A-Za-z0-9_-]+) +(?<f>[A-Za-z0-9_/.]+)") | "\(.r)/\(.f | sub("\\.lean$"; "") | split("/") | last)") // "-";
def count($re): [scan($re)] | length;
fromjson? | select((.type == "assistant" or .type == "user") and .timestamp and (.isMeta | not))
| (.timestamp | ms) as $t | .message as $m
| if .type == "assistant" then
    $m.content[] | [$t, "a", $m.id, ($m.usage.output_tokens // 0), ($m.usage.cache_read_input_tokens // 0),
      (($m.usage.cache_creation_input_tokens // 0) + ($m.usage.input_tokens // 0)), .type,
      (if .type == "tool_use" then .id, kind, lbl else "-", "-", "-" end)]
  elif ($m.content | type) == "array" and ($m.content | any(.type == "tool_result")) then
    $m.content[] | select(.type == "tool_result") | (.content | txt) as $r
    | [$t, "r", .tool_use_id, ($r | count("[Uu]nknown (identifier|constant)|does not contain|[Ii]nvalid field")), ($r | count("[Tt]ype mismatch|failed to synthesize")),
       ($r | count("unsolved goals|linarith failed|simp. made no progress|omega could not|[Tt]actic .{0,40}failed")), ($r | count("timed out|maximum (heartbeats|recursion)")), ($r | count("expected token|unexpected token"))]
  else [$t, "u"] end | @tsv]==]

-- Turns the lines of one transcript into steps.
local function steps(lines)
  local out, last, tools, seen = {}, nil, {}, {}
  for line in lines do
    local c = {}
    for x in (line .. "\t"):gmatch("([^\t]*)\t") do c[#c + 1] = x end
    local t = tonumber(c[1])
    local s = { t0 = last or t, t1 = t }
    if c[2] == "a" then
      s.kind = c[7] == "thinking" and "think" or "write"
      if not seen[c[3]] then
        seen[c[3]] = true
        s.out, s.cached, s.fresh = tonumber(c[4]), tonumber(c[5]), tonumber(c[6])
      end
      if c[7] == "tool_use" then tools[c[8]] = { kind = c[9], label = c[10] } end
    elseif c[2] == "r" then
      local tool = tools[c[3]] or { kind = "other", label = "-" }
      s.kind, s.label = tool.kind, tool.label
      if tool.kind == "lean" then
        s.name, s.types, s.goal, s.slow, s.syntax = tonumber(c[4]), tonumber(c[5]), tonumber(c[6]), tonumber(c[7]), tonumber(c[8])
      end
    else s.kind = "person" end
    -- Lines of tools that ended while the model already spoke can be out of order.
    if s.t1 < s.t0 then s.t0 = s.t1 end
    last = math.max(last or t, t)
    out[#out + 1] = s
  end
  return out
end

local KINDS = { "think", "write", "lean", "search", "files", "other" }
local FAIL = { { "name", "unknown name" }, { "types", "wrong type or instance" }, { "goal", "goal not closed" }, { "slow", "too slow" }, { "syntax", "syntax" } }
local function report(id, list)
  local ms, n = { person = 0 }, {}
  local out, cached, fresh, turns, fails = 0, 0, 0, 0, {}
  for _, s in ipairs(list) do
    ms[s.kind] = (ms[s.kind] or 0) + s.t1 - s.t0; n[s.kind] = (n[s.kind] or 0) + 1
    if s.out then out, cached, fresh, turns = out + s.out, cached + s.cached, fresh + s.fresh, turns + 1 end
    for _, f in ipairs(FAIL) do fails[f[1]] = (fails[f[1]] or 0) + (s[f[1]] or 0) end
  end
  local work = 0
  for _, k in ipairs(KINDS) do work = work + (ms[k] or 0) end
  print(("%s: %.0f s of work, %.0f s waiting for a person; %d model turns, %d tokens written, %d read fresh, %d from cache")
    :format(id, work / 1000, ms.person / 1000, turns, out, fresh, cached))
  for _, k in ipairs(KINDS) do
    if n[k] then print(("  %-7s %7.0f s  %3.0f %%  %4d steps"):format(k, ms[k] / 1000, 100 * ms[k] / math.max(work, 1), n[k])) end
  end
  local made = ((ms.think or 0) + (ms.write or 0)) / 1000
  if made > 0 then print(("  the model writes %.0f tokens a second, thinking and waiting included"):format(out / made)) end
  local why = {}
  for _, f in ipairs(FAIL) do if (fails[f[1]] or 0) > 0 then why[#why + 1] = f[2] .. " " .. fails[f[1]] end end
  if #why > 0 then print("  messages in Lean's answers: " .. table.concat(why, ", ")) end
end

local function save(id, list)
  local mark = TELEMETRY .. "/writer-" .. id .. ".mark"
  local f = io.open(mark); local done = tonumber(f and f:read("l") or "0") or 0; if f then f:close() end
  local r = assert(io.open("/dev/urandom", "rb"))
  local function hex(k) return (r:read(k):gsub(".", function(c) return ("%02x"):format(c:byte()) end)) end
  local trace, n, newest = hex(16), 0, done
  local text = {}
  for _, s in ipairs(list) do
    if s.t1 > done then
      local as = { ('{"key":"writer.agent","value":{"stringValue":"%s"}}'):format(id) }
      if s.label and s.label ~= "-" then as[#as + 1] = ('{"key":"check.label","value":{"stringValue":"%s"}}'):format(s.label) end
      for k, v in pairs({ ["tokens.out"] = s.out, ["tokens.cached"] = s.cached, ["tokens.fresh"] = s.fresh, ["fail.name"] = s.name,
        ["fail.types"] = s.types, ["fail.goal"] = s.goal, ["fail.slow"] = s.slow, ["fail.syntax"] = s.syntax }) do
        as[#as + 1] = ('{"key":"%s","value":{"intValue":"%d"}}'):format(k, v)
      end
      text[#text + 1] = ('{"resourceSpans":[{"resource":{"attributes":[{"key":"service.name","value":{"stringValue":"writer"}}]},"scopeSpans":[{"scope":{"name":"writer"},"spans":[{"traceId":"%s","spanId":"%s","name":"writer.%s","kind":1,"startTimeUnixNano":"%d000000","endTimeUnixNano":"%d000000","attributes":[%s]}]}]}]}\n')
        :format(trace, hex(8), s.kind, s.t0, s.t1, table.concat(as, ","))
      n, newest = n + 1, math.max(newest, s.t1)
    end
  end
  r:close()
  if n == 0 then return 0 end
  local o = assert(io.open(("%s/spans-%d.jsonl"):format(TELEMETRY, os.time() // 86400), "a")); o:write(table.concat(text)); o:close()
  f = assert(io.open(mark, "w")); f:write(newest, "\n"); f:close()
  return n
end

if arg[1] == "self-test" then
  local t = { "1000\tu", "4000\ta\tm1\t50\t900\t10\tthinking\t-\t-\t-", "6000\ta\tm1\t50\t900\t10\ttool_use\tT\tlean\trun/X",
    "6500\tr\tT\t2\t0\t1\t0\t0", "9500\ta\tm2\t20\t950\t5\ttext\t-\t-\t-", "19500\tu" }
  local i, sum, tokens = 0, {}, 0
  local s = steps(function() i = i + 1; return t[i] end)
  for _, x in ipairs(s) do sum[x.kind] = (sum[x.kind] or 0) + x.t1 - x.t0; tokens = tokens + (x.out or 0) end
  assert(sum.think == 3000 and sum.write == 5000 and sum.lean == 500 and sum.person == 10000, "times")
  assert(tokens == 70, "a message with two parts counts its tokens once")
  assert(s[4].name == 2 and s[4].goal == 1 and s[4].label == "run/X", "failures")
  print("ok"); os.exit(0)
end

local files, keep = {}, false
for _, a in ipairs(arg) do if a == "--save" then keep = true else files[#files + 1] = a end end
if #files == 0 then
  local p = io.popen("ls -t " .. q(HOME) .. "/.claude/projects/*/*.jsonl 2>/dev/null"); local main = p:read("l"); p:close()
  if not main then print("no transcripts"); os.exit(1) end
  files[1] = main
  p = io.popen("ls " .. q((main:gsub("%.jsonl$", ""))) .. "/subagents/*.jsonl 2>/dev/null")
  for f in p:lines() do files[#files + 1] = f end
  p:close()
end
for _, f in ipairs(files) do
  local p = io.popen("jq -Rr " .. q(JQ) .. " " .. q(f)); local list = steps(p:lines())
  if not p:close() then io.stderr:write("cannot read this transcript\n"); os.exit(1) end
  local id = f:match("([^/]+)%.jsonl$"):gsub("^agent%-", ""):sub(1, 8)
  report(id, list)
  if keep then print("  saved " .. save(id, list) .. " new steps") end
end
