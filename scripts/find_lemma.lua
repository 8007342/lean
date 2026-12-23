#!/usr/bin/env lua
-- Finds Mathlib lemmas and our own through the running service. For people and agents: no JSON to quote.
--
--   lua scripts/find_lemma.lua "a bounded entire function is constant"
--   lua scripts/find_lemma.lua "divisors are at most the number" --goal "(a b : ℕ) (h : a ∣ b) (hb : 0 < b) : a ≤ b"
--
-- --goal: what follows `example`. An idle Lean then tries the nearest theorems on it and says which close it.
-- -k N: how many hits (default 8). --no-own: Mathlib only. --one-layer: without the second embedder; for comparisons.
-- --allow FILE: print only names on that allowlist (lean/FermatEra/allowlist.txt format; ours always pass) and say
-- how many were dropped; the service is asked as before, so ask with a larger -k.
-- Exit 0: something found; 1: nothing; 75: no service. Request fields: tools/lemma-finder/PROTOCOL.md.
local FINDER = os.getenv("LEMMA_FINDER") or ((os.getenv("CARGO_TARGET_DIR")
  or ((os.getenv("HOME") or "") .. "/.cache/tillandsias-project/cargo/target")) .. "/release/lemma-finder")
local query, goal, k, own, second, allow
local i = 1
while arg[i] do
  local a = arg[i]
  if a == "--goal" then i = i + 1; goal = arg[i]
  elseif a == "-k" then i = i + 1; k = math.tointeger(tonumber(arg[i] or ""))
  elseif a == "--no-own" then own = "false"
  elseif a == "--one-layer" then second = "false"
  elseif a == "--allow" then i = i + 1; allow = arg[i]; if not allow then query = nil; break end
  elseif not query and a:sub(1, 1) ~= "-" then query = a
  else query = nil; break end
  i = i + 1
end
if not (query or goal) or (k and (k < 1 or k > 100)) then
  io.stderr:write('usage: find_lemma.lua "<words or a name>" [--goal "(x : T) : P x"] [-k 8] [--no-own] [--one-layer] [--allow <file>]\n'); os.exit(2)
end
local function q(s) return "'" .. s:gsub("'", "'\\''") .. "'" end
local function json(s) return '"' .. s:gsub('[%c"\\]', function(c) return ("\\u%04x"):format(c:byte()) end) .. '"' end
local FILTER = [[def one: "  \(.name)  \(.signature | gsub("\\s+"; " ") | .[0:260])\(if .usable == false then "   <-- " + (.warning // "cannot be used") else "" end)";
if .refused and (.hits == null) and .refused != "no-confident-hit" then "refused\t\(.refused): \(.detail)" else
  (if .goal_error then "Lean does not understand the goal: \(.goal_error[0:300])" else empty end),
  (if .goal_skipped then "The goal was not tried: \(.goal_skipped)" else empty end),
  (if (.closes // []) != [] then "These close the goal:", (.closes[:8][] | one) else empty end),
  (if .closes == [] then "None of the nearest closes the goal alone." else empty end),
  (if (.applies // []) != [] then "These fit and leave something to prove:", (.applies[:6][] | one) else empty end),
  (if (.own // []) != [] then "Ours:", (.own[] | one) else empty end),
  (if (.own_leads // []) != [] then "Ours, not facts:", (.own_leads[] | one) else empty end),
  (if .refused then "Mathlib seems to lack this. Nearest:", (.nearest // [] | .[] | one) else "Mathlib:", (.hits[] | one) end) end]]
local name = os.tmpname()
local f = assert(io.open(name, "w"))
f:write('{"v":1,"kind":"search","k":', k or 8, query and ',"query":' .. json(query) or "", goal and ',"goal":' .. json(goal) or "",
  own and ',"own":false' or "", second and ',"second":false' or "", "}\n")
f:close()
local p = io.popen(q(FINDER) .. " ask < " .. q(name) .. " 2>&1 | jq -r " .. q(FILTER) .. " 2>&1")
local out = p:read("a"); p:close(); os.remove(name)
if out == "" or out:match("^refused\t") then print("no answer: " .. out:gsub("^refused\t", "")); os.exit(75) end
if allow then
  local allowed = dofile((arg[0]:match("^(.*)/[^/]+$") or ".") .. "/era_check.lua").read_allow(allow)
  local kept, dropped = {}, 0
  for line in out:gmatch("[^\n]*\n?") do
    local name = line:match("^  (%S+)")
    if name and not allowed(name) then dropped = dropped + 1 else kept[#kept + 1] = line end
  end
  out = table.concat(kept) .. (dropped > 0 and ("(" .. dropped .. " not on " .. allow .. ", left out)\n") or "")
end
io.write(out)
if allow and not out:find("\n  %S") and not out:find("^  %S") then os.exit(1) end
os.exit(out:find("Mathlib seems to lack this", 1, true) and not out:find("Ours:", 1, true) and not out:find("These close", 1, true) and 1 or 0)
