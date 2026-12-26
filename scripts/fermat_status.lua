#!/usr/bin/env lua
-- The live numbers of the "Fermat's margin" pages, in lean/FermatEra/status.json (read by scripts/site-fermat.mjs).
--
--   lua scripts/fermat_status.lua           run Lean (fidelity checks, era check of the calibration), read the judges' cache, write
--   lua scripts/fermat_status.lua --check   fail if status.json is older than the files it describes
--   lua scripts/fermat_status.lua --self-test  the doc comment reader and the scores, without Lean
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

-- The position after the block comment that opens at `i` ("/-", "/--" or "/-!"). Block comments nest in Lean.
local function comment_end(text, i)
  local depth, p = 1, i + 2
  while depth > 0 do
    local a = text:find("[/-][/-]", p)
    if not a then return #text + 1 end
    local two = text:sub(a, a + 1)
    if two == "/-" then depth, p = depth + 1, a + 2
    elseif two == "-/" then depth, p = depth - 1, a + 2
    else p = a + 1 end
  end
  return p
end

-- The doc comment of each theorem of the library: its source, in the book's words. A doc comment belongs to the
-- declaration that follows it (attributes, modifiers and plain comments may stand between), never to a later one;
-- a theorem without one is not in the table.
local MODIFIER = { private = true, protected = true, noncomputable = true, nonrec = true, public = true }
local function docs(text)
  local out, doc, p = {}, nil, 1
  while p <= #text do
    local c2 = text:sub(p, p + 1)
    if text:find("^%s", p) then p = text:find("%S", p) or #text + 1
    elseif c2 == "/-" then
      local e = comment_end(text, p)
      if text:sub(p, p + 2) == "/--" then
        doc = text:sub(p + 3, e - 3):gsub("%s+", " "):gsub("^ ", ""):gsub(" $", "")
      end
      p = e
    elseif c2 == "--" then p = text:find("\n", p, true) or #text + 1
    elseif c2 == "@[" then p = select(2, text:find("^@%b[]", p)) or p + 1; p = p + 1
    else
      local word = text:match("^[%w_.']+", p) or text:sub(p, p)
      p = p + #word
      if word == "theorem" or word == "lemma" then
        local name = text:match("^%s+([%w_.']+)", p)
        if name then out[name] = doc end
        doc = nil
      elseif not MODIFIER[word] then doc = nil end
    end
  end
  return out
end

-- One set's scores as the pages read them. A judge that has not finished the set is left out; there is a vote only
-- when model judges finished it.
local function scores(S)
  local rows = {}
  for _, r in ipairs(S.rows) do
    if not r.partial then
      rows[#rows + 1] = { judge = r.judge, kind = r.kind, caught = r.caught, unfaithful = r.unfaithful, passed = r.passed,
        faithful = r.faithful, abstain = r.abstain, seconds = math.floor(r.seconds + 0.5), alarms = r.alarms }
    end
  end
  local v = S.vote
  return { items = S.items, rows = rows, vote = v.models > 0 and { caught = v.caught, unfaithful = v.unfaithful,
    passed = v.passed, faithful = v.faithful, models = v.models, alarms = v.alarms, missed = v.missed } or nil }
end

local function self_test()
  local d = docs([[
/-! ## A heading -/
/-- **One**:
two  lines. -/
theorem one : True := trivial
/-- A definition. -/
def P (p : ℕ) : Prop := 1 < p - 1

theorem bare (p : ℕ) : P p ↔ P p := by
  rfl -- not a /-- doc -/
/-- Three, with /- a comment -/ inside. -/
@[simp, aesop (rule_sets := [x])] protected
-- a note
theorem three' : True := trivial
/-! no doc -/
theorem four : True := trivial
/- /-- hidden -/ theorem hidden : True := trivial -/
/-- Five. -/ private lemma five : True := trivial
]])
  assert(d.one == "**One**: two lines.", "a doc comment of two lines")
  assert(d.bare == nil, "a theorem after a documented definition has no text")
  assert(d["three'"] == "Three, with /- a comment -/ inside.", "nesting, attributes, modifiers and comments")
  assert(d.four == nil, "a heading is not a doc comment")
  assert(d.hidden == nil and d.five == "Five.", "comments are skipped")
  -- Every statement of the library: the text is a doc comment that ends right before it, or empty when there is none.
  local lib = read(LIB)
  local real, stmts, order = docs(lib), dofile(ROOT .. "/scripts/fidelity.lua").statements(lib)
  for _, name in ipairs(order) do
    local before = lib:sub(1, assert(lib:find("\ntheorem " .. name .. "%f[^%w_]")) - 1)
    assert((real[name] ~= nil) == (before:sub(-2) == "-/"), name)
    assert(not (real[name] or ""):find("-/", 1, true), name .. ": Lean source in the text")
  end
  assert(stmts.ePrime_iff and real.ePrime_iff == nil and real.euclid_VII_30_e == "**Euclid VII.30**, with Euclid's prime.", "library")
  local row = { judge = "refute", kind = "lean", caught = 1, unfaithful = 2, passed = 2, faithful = 2, abstain = 3, seconds = 1.6, alarms = {} }
  local s = scores({ items = 4, rows = { row, { judge = "half", partial = true } }, vote = { models = 0 } })
  assert(#s.rows == 1 and s.rows[1].seconds == 2 and s.vote == nil, "scores: no partial judge, no vote without models")
  print("ok: fermat_status self-test")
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
  -- Two test sets, two entries: their numbers are never added up.
  local judges, codex = scores(J.summary()), scores(J.summary("codex"))
  local date = sh("date -u +%Y-%m-%d"):match("%S+")
  local commit = sh("git rev-parse --short HEAD"):match("%S+")
  local status = {
    asOf = date, commit = commit,
    library = library,
    fidelity = { checks = nchecks, accepted = accepted, statements = #library },
    calibration = cal,
    judges = judges,
    judges_codex = codex,
  }
  local f = assert(io.open(OUT, "w")); f:write(enc(status) .. "\n"); f:close()
  print(string.format("wrote %s: %d statements, %d fidelity checks (%s), calibration %s, %d judges, %d on the codex set",
    OUT:sub(#ROOT + 2), #library, nchecks, accepted and "accepted" or "NOT accepted", cal.passes and "passes" or "FAILS", #judges.rows, #codex.rows))
  return (accepted and cal.passes) and 0 or 1
end

if arg[1] == "--self-test" then self_test(); os.exit(0) end
if arg[1] == "--check" then
  local newest = sh("git log -1 --format=%ct -- lean/LeanBoard/FermatEra lean/FermatEra/judge scripts/judge.lua scripts/fidelity.lua"):match("%d+")
  local mine = sh("git log -1 --format=%ct -- lean/FermatEra/status.json"):match("%d+")
  if not mine or (newest and tonumber(newest) > tonumber(mine)) then
    print("lean/FermatEra/status.json is older than what it describes: run lua scripts/fermat_status.lua"); os.exit(1)
  end
  print("ok: lean/FermatEra/status.json is up to date"); os.exit(0)
end
if arg[1] then io.stderr:write("usage: fermat_status.lua [--check | --self-test]\n"); os.exit(2) end
os.exit(main())
