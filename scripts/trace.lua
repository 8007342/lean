#!/usr/bin/env lua
-- Appends one finished span to lean/journal/<run>/spans.jsonl. Interim format: the design in
-- openspec/changes/proof-provenance/journal.md decides the final one.
--
--   lua scripts/trace.lua <run> <name> <start> <end> [parent=<span id>] [key=value ...]
--
-- Times are UTC, like 2026-12-20T08:00:00Z. Prints the new span id. Attributes must hold no
-- prompts, proof text, file paths, host names or personal data.
local run, name, t0, t1 = arg[1], arg[2], arg[3], arg[4]
local TIME = "^%d%d%d%d%-%d%d%-%d%dT%d%d:%d%d:%d%dZ$"
if not (t1 and run:match("^[%w%-]+$") and t0:match(TIME) and t1:match(TIME) and t0 <= t1) then
  io.stderr:write("usage: trace.lua <run> <name> <start> <end> [parent=<id>] [key=value ...]\n")
  os.exit(2)
end
local dir = (arg[0]:match("^(.*)/scripts/[^/]+$") or ".") .. "/lean/journal/" .. run
local function hex(bytes)
  local f = assert(io.open("/dev/urandom", "rb"))
  local s = f:read(bytes); f:close()
  return (s:gsub(".", function(c) return ("%02x"):format(c:byte()) end))
end
local function json(s)
  return '"' .. s:gsub('[%c"\\]', function(c) return ("\\u%04x"):format(c:byte()) end) .. '"'
end
local f = io.open(dir .. "/trace_id")
local trace = f and f:read("l")
if f then f:close() else
  trace = hex(16)
  f = assert(io.open(dir .. "/trace_id", "w")); f:write(trace, "\n"); f:close()
end
local parent, attrs = "", {}
for i = 5, #arg do
  local k, v = arg[i]:match("^([%w_.]+)=(.*)$")
  if not k then io.stderr:write("bad attribute: " .. arg[i] .. "\n"); os.exit(2) end
  if k == "parent" then parent = v
  else attrs[#attrs + 1] = json(k) .. ":" .. (v:match("^%d+$") or json(v)) end
end
local span = hex(8)
f = assert(io.open(dir .. "/spans.jsonl", "a"))
f:write(('{"trace_id":%s,"span_id":%s,"parent_span_id":%s,"name":%s,"start":%s,"end":%s,"attributes":{%s}}\n')
  :format(json(trace), json(span), json(parent), json(name), json(t0), json(t1), table.concat(attrs, ",")))
f:close()
print(span)
