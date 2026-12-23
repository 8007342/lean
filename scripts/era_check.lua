#!/usr/bin/env lua
-- Does a proof of ours use only what is on an allowlist? For the Fermat-era library (plan/fermat-margin.md, part 3).
--
--   lua scripts/era_check.lua LeanBoard.FermatEra.Descent                 every declaration of the module
--   lua scripts/era_check.lua LeanBoard.FermatEra.Descent Some.theorem    only the declarations under these names
--   lua scripts/era_check.lua --allow lean/FermatEra/other.txt <module>   another list (default lean/FermatEra/allowlist.txt)
--   lua scripts/era_check.lua --no-build <module>                         skip `lake build <module>` first
--   lua scripts/era_check.lua --self-test                                 lean/LeanBoard/FermatEra/CheckTest.lean
--
-- Builds the module, then runs lean/EraCheck.lean on it: one Lean at a time (a lock), LEAN_NUM_THREADS=1.
-- Prints "ok: N constants, all allowed" and exits 0, or each forbidden constant with the declaration of ours that
-- uses it first and exits 1. Exit 2: bad input or Lean could not run. The list format is in the allowlist itself.
-- Also a library: `dofile("scripts/era_check.lua").read_allow(path)` gives a function name -> allowed?, without Lean.
local M = {}
local ROOT = (arg and arg[0] or ""):match("^(.*)/scripts/[^/]+$") or "."

-- Reads an allowlist into a test `allowed(name)`. Same rules as lean/EraCheck.lean.
function M.read_allow(path, acc, depth)
  acc = acc or { names = {}, prefixes = {} }
  depth = depth or 0
  assert(depth <= 8, path .. ": includes nest too deep")
  local f = assert(io.open(path), "cannot read " .. path)
  for raw in f:lines() do
    local line = raw:gsub("#.*", ""):match("^%s*(.-)%s*$")
    local words = {}
    for w in line:gmatch("%S+") do words[#words + 1] = w end
    if #words == 2 and words[1] == "prefix" then acc.prefixes[#acc.prefixes + 1] = words[2]
    elseif #words == 2 and words[1] == "allow" and words[2] == "plumbing" then acc.plumbing = true
    elseif #words == 2 and words[1] == "leaf" then acc.leaves = acc.leaves or {}; acc.leaves[#acc.leaves + 1] = words[2]
    elseif #words == 2 and words[1] == "include" then
      M.read_allow((path:match("^(.*)/[^/]*$") or ".") .. "/" .. words[2], acc, depth + 1)
    elseif #words == 1 then acc.names[words[1]] = true
    elseif #words > 0 then error(path .. ": cannot read the line `" .. raw .. "`") end
  end
  f:close()
  return function(name)
    if acc.names[name] or name:find("^LeanBoard%.") then return true end
    for _, p in ipairs(acc.prefixes) do if name:sub(1, #p) == p then return true end end
    return false
  end
end

local function q(s) return "'" .. s:gsub("'", "'\\''") .. "'" end

-- Runs a command in lean/, waiting while the host has no room for a Lean (exit 69, runtime_busy).
local function run(cmd)
  for _ = 1, 20 do
    local p = io.popen("cd " .. q(ROOT .. "/lean") .. " && flock .lake/era-check.lock env LEAN_NUM_THREADS=1 " .. cmd .. " 2>&1")
    local out = p:read("a")
    local _, _, code = p:close()
    if not (code == 69 and out:find("runtime_busy", 1, true)) then return out, code end
    io.stderr:write("Lean is busy on this computer; waiting\n")
    os.execute("sleep 15")
  end
  return "error: Lean did not start\n", 2
end

-- Returns the output and exit code of the check.
function M.check(module, allow, names, build)
  if build ~= false then
    local out, code = run("lake build " .. q(module))
    if code ~= 0 then return "error: " .. module .. " did not build\n" .. out, 2 end
  end
  local args = { "lake env lean --run EraCheck.lean", q(module), q(allow) }
  for _, n in ipairs(names or {}) do args[#args + 1] = q(n) end
  return run(table.concat(args, " "))
end

local function main()
  local allow, build, module, names, selftest = nil, true, nil, {}, false
  local i = 1
  while arg[i] do
    local a = arg[i]
    if a == "--allow" then i = i + 1; allow = arg[i]
    elseif a == "--no-build" then build = false
    elseif a == "--self-test" then selftest = true
    elseif a:sub(1, 1) == "-" then module = nil; break
    elseif not module then module = a
    else names[#names + 1] = a end
    i = i + 1
  end
  if selftest then
    local test = ROOT .. "/scripts/era_check.test.lua"
    os.exit(os.execute("lua " .. q(test)) and 0 or 1)
  end
  if not module then
    io.stderr:write("usage: era_check.lua [--allow <file>] [--no-build] <module> [<declaration or namespace>...] | --self-test\n")
    os.exit(2)
  end
  -- EraCheck.lean runs in lean/, so the list is given from there.
  allow = allow or "lean/FermatEra/allowlist.txt"
  if allow:sub(1, 1) ~= "/" then
    local cwd = io.popen("pwd"):read("l")
    allow = cwd .. "/" .. allow
  end
  local out, code = M.check(module, allow, names, build)
  io.write(out)
  os.exit(code == 0 and 0 or code == 1 and 1 or 2)
end

if arg and arg[0] and arg[0]:match("era_check%.lua$") then main() end
return M
