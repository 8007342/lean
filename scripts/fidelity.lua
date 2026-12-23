#!/usr/bin/env lua
-- Fidelity of the Fermat-era library: is each statement checked for being non-vacuous, for needing each of its
-- hypotheses, and against an example of its book? (lean/LeanBoard/FermatEra/Fidelity/Books.lean, plan/fermat-margin.md)
--
--   lua scripts/fidelity.lua              coverage table, then Lean on the checks (warm Lean first), with times
--   lua scripts/fidelity.lua --no-lean    coverage table only
--   lua scripts/fidelity.lua --self-test  the coverage reader on a small text, without Lean
--
-- Exit 0: every statement is covered and Lean accepts every check; 1: a gap or a rejected check; 2: Lean could not run.
-- This does not say that a statement is faithful: a person and the model judges decide that. It says what Lean showed.
local M = {}
local ROOT = (arg and arg[0] or ""):match("^(.*)/scripts/[^/]+$") or "."
local LIB = "LeanBoard/FermatEra/Library/Books.lean"
local FID = "LeanBoard/FermatEra/Fidelity/Books.lean"

local function read(p) local f = assert(io.open(p), "cannot read " .. p); local s = f:read("a"); f:close(); return s end
local function clock() local p = io.popen("date +%s.%N"); local t = tonumber(p:read("l")); p:close(); return t end

-- Statements of the library: name -> number of hypotheses (binders named h…, as the library writes them).
function M.statements(text)
  local out, order = {}, {}
  for name, sig in text:gmatch("\ntheorem ([%w_]+)(.-):=") do
    local n = 0
    for _ in sig:gmatch("%(h[%w_']*%s*:") do n = n + 1 end
    out[name] = n; order[#order + 1] = name
  end
  return out, order
end

-- Checks of the fidelity file: kind -> list of names, from its three namespaces.
function M.checks(text)
  local out = { nonvacuous = {}, needed = {}, book = {} }
  local ns
  for line in text:gmatch("[^\n]*") do
    local open = line:match("^namespace (%w+)$")
    if open and out[open] then ns = open
    elseif line:match("^end %w+$") then ns = nil
    elseif ns then
      local name = line:match("^theorem ([%w_]+)")
      if name then out[ns][#out[ns] + 1] = name end
    end
  end
  return out
end

-- One row per statement: hypotheses, and how many checks of each kind name it.
function M.coverage(stmts, order, checks)
  local rows, gaps = {}, 0
  for _, s in ipairs(order) do
    local r = { name = s, hyps = stmts[s], nonvacuous = 0, needed = 0, book = 0 }
    for kind, names in pairs(checks) do
      for _, c in ipairs(names) do
        if c == s or (kind == "needed" and c:sub(1, #s + 1) == s .. "_") then r[kind] = r[kind] + 1 end
      end
    end
    r.gap = {}
    if r.book == 0 then r.gap[#r.gap + 1] = "no book example" end
    if r.hyps > 0 and r.nonvacuous == 0 then r.gap[#r.gap + 1] = "not shown non-vacuous" end
    if r.needed < r.hyps then r.gap[#r.gap + 1] = (r.hyps - r.needed) .. " hypothesis not shown needed" end
    if #r.gap > 0 then gaps = gaps + 1 end
    rows[#rows + 1] = r
  end
  return rows, gaps
end

local function table_of(rows)
  local t = { string.format("%-34s %5s %10s %7s %5s  %s", "statement", "hyps", "nonvacuous", "needed", "book", "gaps") }
  for _, r in ipairs(rows) do
    t[#t + 1] = string.format("%-34s %5d %10d %7d %5d  %s", r.name, r.hyps, r.nonvacuous, r.needed, r.book,
      #r.gap > 0 and table.concat(r.gap, "; ") or "-")
  end
  return table.concat(t, "\n")
end

local function self_test()
  local lib = "\ntheorem a {x : ℤ} (hx : x ≠ 0) (hy : 0 < x) : x = x := rfl\ntheorem b : True := trivial\n"
  local fid = "namespace nonvacuous\ntheorem a : True := trivial\nend nonvacuous\nnamespace needed\ntheorem a_hx : True := trivial\n"
    .. "end needed\nnamespace book\ntheorem a : True := trivial\ntheorem b : True := trivial\nend book\n"
  local s, o = M.statements(lib)
  assert(s.a == 2 and s.b == 0 and #o == 2, "statements")
  local rows, gaps = M.coverage(s, o, M.checks(fid))
  assert(gaps == 1 and rows[1].gap[1] == "1 hypothesis not shown needed" and #rows[2].gap == 0, "coverage")
  print("ok: fidelity self-test")
end

local function main(args)
  if args[1] == "--self-test" then self_test(); return 0 end
  local t0 = clock()
  local stmts, order = M.statements(read(ROOT .. "/lean/" .. LIB))
  local fid = read(ROOT .. "/lean/" .. FID)
  local rows, gaps = M.coverage(stmts, order, M.checks(fid))
  print(table_of(rows))
  print(string.format("%d statements, %d with gaps (%.2f s)", #rows, gaps, clock() - t0))
  if args[1] == "--no-lean" then return gaps == 0 and 0 or 1 end
  local lean_run = dofile(ROOT .. "/scripts/lean_run.lua")
  local function run(cmd)
    local p = io.popen("cd '" .. ROOT .. "' && " .. cmd .. " 2>&1"); local out = p:read("a")
    local _, _, code = p:close(); return out, code
  end
  local t1, info = clock(), {}
  local out, rc = lean_run.check(run, FID, 300, "", info)
  local dt = clock() - t1
  if not out then print("error: Lean could not run"); return 2 end
  local errors = select(2, out:gsub("error:", "")) + select(2, out:gsub("declaration uses .sorry.", ""))
  print(string.format("Lean on %s: %s (%.1f s, %s)", FID, rc == 0 and errors == 0 and "every check accepted"
    or (errors .. " errors"), dt, info.warm_used and "warm" or "cold"))
  if rc ~= 0 or errors > 0 then io.write(out); return 1 end
  return gaps == 0 and 0 or 1
end

if arg and arg[0] and arg[0]:match("fidelity%.lua$") then os.exit(main(arg)) end
return M
