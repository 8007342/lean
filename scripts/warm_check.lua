#!/usr/bin/env lua
-- Checks project files on the warm Lean, together with the project files they import, without building anything.
--
--   lua scripts/warm_check.lua <run> <file> [<file> ...]     file: a path below lean/, like LeanBoard/Proofs/X.lean
--   lua scripts/warm_check.lua <run> start                   marks the start of a run for scripts/lemma_clock.lua
--
-- Prints the errors and `sorry`s of each file with the line numbers of that file, and only counts those of its imports.
-- Exit 0: every file is fine; 1: some are not; 75: no warm Lean answered. This is not the verdict:
-- `proved` comes only from scripts/check_proofs.lua.
local ROOT = arg[0]:match("^(.*)/scripts/[^/]+$") or "."
local FINDER = os.getenv("LEMMA_FINDER") or ((os.getenv("CARGO_TARGET_DIR")
  or ((os.getenv("HOME") or "") .. "/.cache/tillandsias-project/cargo/target")) .. "/release/lemma-finder")
local run = arg[1]
if not (run and arg[2] and run:match("^[%w%-_]+$")) then
  io.stderr:write("usage: warm_check.lua <run> <file>|start ...\n"); os.exit(2)
end
local function q(s) return "'" .. s:gsub("'", "'\\''") .. "'" end
local function json(s)
  return '"' .. s:gsub('[%c"\\]', function(c) return ("\\u%04x"):format(c:byte()) end) .. '"'
end
-- One request; returns the reply as tab-separated lines made by jq.
local function ask(code, label, filter)
  local name = os.tmpname()
  local f = assert(io.open(name, "w"))
  f:write('{"v":1,"kind":"check","timeout_s":170,"label":', json(label), ',"code":', json(code), "}\n"); f:close()
  local p = io.popen(q(FINDER) .. " ask < " .. q(name) .. " 2>&1 | jq -r " .. q(filter) .. " 2>&1")
  local out = p:read("a"); p:close(); os.remove(name)
  return out
end
if arg[2] == "start" then
  local out = ask("import Mathlib\nexample : 1 = 1 := rfl", run .. "/start", ".ok")
  print("start " .. run .. ": " .. out:gsub("%s+$", "")); os.exit(out:match("^true") and 0 or 75)
end

local function read(path)
  local f = io.open(ROOT .. "/lean/" .. path)
  if not f then io.stderr:write("no such file: lean/" .. path .. "\n"); os.exit(2) end
  local s = f:read("a"); f:close(); return s
end
-- The files in the order Lean needs them.
local function order(path, seen, list)
  if seen[path] then return list end
  seen[path] = true
  for m in ("\n" .. read(path)):gmatch("\n%s*import%s+(LeanBoard[%w_%.]*)") do order(m:gsub("%.", "/") .. ".lean", seen, list) end
  list[#list + 1] = path
  return list
end
local FILTER = [[if .refused then "refused\t\(.refused)\t\(.detail)" else
  "done\t\(.ok)", (.diagnostics[] | select(.severity == "error" or (.message | test("declaration uses .?sorry")))
  | [.severity, (.line | tostring), (.message | gsub("\n"; "\u0001") | gsub("\t"; " "))] | join("\t")) end]]
local worst = 0
for i = 2, #arg do
  local parts, line, first = { "import Mathlib\n" }, 1, 1
  for _, path in ipairs(order(arg[i], {}, {})) do
    first = line + 1 -- lines before this file's first line, with the `section` line
    local text = "section\n" .. ("\n" .. read(path)):gsub("\n%s*import%s[^\n]*", "\n"):sub(2) .. "\nend\n"
    parts[#parts + 1] = text
    line = line + select(2, text:gsub("\n", ""))
  end
  local t0 = os.time()
  local out = ask(table.concat(parts), run .. "/" .. arg[i]:match("([^/]+)%.lean$"), FILTER)
  local ok, elsewhere, lines = nil, 0, {}
  for l in out:gmatch("[^\n]+") do
    local a, b, c = l:match("^([^\t]*)\t([^\t]*)\t?(.*)$")
    if a == "refused" then print(arg[i] .. ": no warm Lean: " .. b .. " " .. c); os.exit(75)
    elseif a == "done" then ok = b == "true"
    elseif a and tonumber(b) then
      local n = tonumber(b) - first
      if n < 1 then elsewhere = elsewhere + 1
      else lines[#lines + 1] = ("  %s line %d: %s"):format(a, n, (c:gsub("\1", "\n    "):sub(1, 700))) end
    end
  end
  if ok == nil then print(arg[i] .. ": no answer: " .. out:sub(1, 300)); os.exit(75) end
  print(("%s: %s"):format(arg[i], ok and "ok" or "NOT ok"))
  for _, l in ipairs(lines) do print(l) end
  if elsewhere > 0 then print("  (" .. elsewhere .. " errors or sorrys in files it imports)") end
  if not ok then worst = 1 end
end
os.exit(worst)
