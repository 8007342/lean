#!/usr/bin/env lua
-- The live numbers of the "Fermat's margin" pages, in lean/FermatEra/status.json (read by scripts/site-fermat.mjs).
--
--   lua scripts/fermat_status.lua           run Lean (fidelity checks, era check of the calibration), read the judges' cache, write
--   lua scripts/fermat_status.lua --check   fail if status.json is older than the files it describes
--
-- Run it after a change to the library, its fidelity checks, the calibration or a judge run, then node scripts/build-pages.mjs.
-- Everything in the file is measured; the words of the pages are in lean/fermat-margin.json.
local ROOT = (arg and arg[0] or ""):match("^(.*)/scripts/[^/]+$") or "."
if not ROOT:match("^/") then local p = io.popen("cd '" .. ROOT .. "' && pwd"); ROOT = p:read("l"); p:close() end
local OUT = ROOT .. "/lean/FermatEra/status.json"
local LIB = ROOT .. "/lean/LeanBoard/FermatEra/Library/Books.lean"
local FID = ROOT .. "/lean/LeanBoard/FermatEra/Fidelity/Books.lean"
local CAL = "LeanBoard.FermatEra.Calibration.Four"

local function read(p) local f = assert(io.open(p), "cannot read " .. p); local s = f:read("a"); f:close(); return s end
local function sh(cmd) local p = io.popen("cd '" .. ROOT .. "' && " .. cmd .. " 2>&1"); local o = p:read("a"); local _, _, c = p:close(); return o, c end

-- A small JSON writer: tables with only integer keys 1..n are arrays; keys are sorted, so the file diffs cleanly.
local function enc(v, ind)
  ind = ind or ""
  local t = type(v)
  if t == "nil" then return "null" elseif t == "boolean" then return tostring(v)
  elseif t == "number" then return (math.type(v) == "integer" or v == math.floor(v)) and string.format("%d", v) or string.format("%.1f", v)
  elseif t == "string" then
    return '"' .. v:gsub('[%c"\\]', function(c)
      if c == '"' then return '\\"' elseif c == "\\" then return "\\\\" elseif c == "\n" then return "\\n" end
      return string.format("\\u%04x", c:byte())
    end) .. '"'
  end
  local n, is_array = 0, true
  for k in pairs(v) do n = n + 1; if math.type(k) ~= "integer" then is_array = false end end
  if n == 0 then return is_array and "[]" or "{}" end
  local inner, parts = ind .. "  ", {}
  if is_array and #v == n then
    for _, x in ipairs(v) do parts[#parts + 1] = inner .. enc(x, inner) end
    return "[\n" .. table.concat(parts, ",\n") .. "\n" .. ind .. "]"
  end
  local keys = {}
  for k in pairs(v) do keys[#keys + 1] = tostring(k) end
  table.sort(keys)
  for _, k in ipairs(keys) do parts[#parts + 1] = inner .. enc(k) .. ": " .. enc(v[k], inner) end
  return "{\n" .. table.concat(parts, ",\n") .. "\n" .. ind .. "}"
end

-- The first sentence of the doc comment before each theorem of the library: its source, in the book's words.
local function docs(text)
  local out = {}
  for doc, name in text:gmatch("/%-%-(.-)%-/%s*theorem ([%w_]+)") do
    out[name] = doc:gsub("%s+", " "):gsub("^ ", ""):gsub(" $", "")
  end
  return out
end

local function main()
  local F = dofile(ROOT .. "/scripts/fidelity.lua")
  local J = dofile(ROOT .. "/scripts/judge.lua")
  local lib, fid = read(LIB), read(FID)
  local stmts, order = F.statements(lib)
  local rows = F.coverage(stmts, order, F.checks(fid))
  local doc = docs(lib)
  local library = {}
  for _, r in ipairs(rows) do
    library[#library + 1] = { name = r.name, says = doc[r.name] or "", hypotheses = r.hyps, nonvacuous = r.nonvacuous,
      needed = r.needed, book = r.book, gaps = r.gap }
  end
  local nchecks = select(2, fid:gsub("\ntheorem ", ""))
  local fout, fcode = sh("lua scripts/fidelity.lua")
  local accepted = fcode == 0 and fout:find("every check accepted", 1, true) ~= nil
  local cout, ccode = sh("lua scripts/era_check.lua " .. CAL)
  local cal = { module = CAL, passes = ccode == 0 }
  local n, pl, fl = cout:match("ok: (%d+) constants, all allowed %((%d+) of them plumbing, (%d+) from the library")
  if n then cal.constants, cal.plumbing, cal.library = tonumber(n), tonumber(pl), tonumber(fl) end
  local before, bcode = sh("lua scripts/era_check.lua --no-build LeanBoard.Proofs.FermatRightTriangle")
  cal.original_forbidden = bcode == 1 and tonumber(before:match("forbidden: (%d+) of")) or 0
  local bout, bcode = sh("lua scripts/era_check.lua LeanBoard.FermatEra.Calibration.Blind")
  local bn = bout:match("ok: (%d+) constants, all allowed")
  cal.blind = { passes = bcode == 0, constants = bn and tonumber(bn) or nil, module = "LeanBoard.FermatEra.Calibration.Blind" }
  local S = J.summary()
  local judges = {}
  for _, r in ipairs(S.rows) do
    if not r.partial then
      judges[#judges + 1] = { judge = r.judge, kind = r.kind, caught = r.caught, unfaithful = r.unfaithful, passed = r.passed,
        faithful = r.faithful, abstain = r.abstain, seconds = math.floor(r.seconds + 0.5), alarms = r.alarms }
    end
  end
  local date = sh("date -u +%Y-%m-%d"):match("%S+")
  local commit = sh("git rev-parse --short HEAD"):match("%S+")
  local status = {
    asOf = date, commit = commit,
    library = library,
    fidelity = { checks = nchecks, accepted = accepted, statements = #library },
    calibration = cal,
    judges = { items = S.items, rows = judges,
      vote = { caught = S.vote.caught, unfaithful = S.vote.unfaithful, passed = S.vote.passed, faithful = S.vote.faithful,
        models = S.vote.models, alarms = S.vote.alarms, missed = S.vote.missed } },
  }
  local f = assert(io.open(OUT, "w")); f:write(enc(status) .. "\n"); f:close()
  print(string.format("wrote %s: %d statements, %d fidelity checks (%s), calibration %s, %d judges",
    OUT:sub(#ROOT + 2), #library, nchecks, accepted and "accepted" or "NOT accepted", cal.passes and "passes" or "FAILS", #judges))
  return (accepted and cal.passes) and 0 or 1
end

if arg[1] == "--check" then
  local newest = sh("git log -1 --format=%ct -- lean/LeanBoard/FermatEra lean/FermatEra/judge scripts/judge.lua scripts/fidelity.lua"):match("%d+")
  local mine = sh("git log -1 --format=%ct -- lean/FermatEra/status.json"):match("%d+")
  if not mine or (newest and tonumber(newest) > tonumber(mine)) then
    print("lean/FermatEra/status.json is older than what it describes: run lua scripts/fermat_status.lua"); os.exit(1)
  end
  print("ok: lean/FermatEra/status.json is up to date"); os.exit(0)
end
os.exit(main())
