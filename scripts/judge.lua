#!/usr/bin/env lua
-- Judges of fidelity: does a Lean statement say what its source says? Measured on a set with known answers
-- (lean/FermatEra/judge/set.jsonl: library statements, faithful variants, planted mistranslations). plan/fermat-margin.md.
--
--   lua scripts/judge.lua run [judge ...]   judges: refute trivial direct back (default: all); results are cached
--   lua scripts/judge.lua report            per judge: unfaithful caught, faithful passed, seconds; and all of them together
--   lua scripts/judge.lua import <name> <tsv> [map]   an outside judge's verdicts, kept as ext-<name>
--   lua scripts/judge.lua run|report|import ... --set codex   the same on set-codex.jsonl (40 items written by Codex);
--                                           its results are kept apart, in tmp-judge/codex/. Without --set: set.jsonl
--   lua scripts/judge.lua --self-test       parsing and scoring, without Lean or a model
--
-- refute:  CentiLEAN's numeric search and plausible (scripts/centilean.lua, M.attack); a Lean-checked refutation of a
--          statement whose source is true marks it unfaithful. It cannot judge a true statement.
-- trivial: cheap tactics that prove the statement mark it "maybe empty"; a theorem of a book is rarely one `simp`.
-- direct:  a local model reads source and statement and answers FAITHFUL or UNFAITHFUL.
-- back:    the model first translates the Lean into English without seeing the source, then compares the two.
-- A judge may abstain. No judge decides: a person does (lean/reviews.json). Nothing leaves this computer.
local M = {}
local ROOT = (arg and arg[0] or ""):match("^(.*)/scripts/[^/]+$") or "."
if not ROOT:match("^/") then local p = io.popen("cd '" .. ROOT .. "' && pwd"); ROOT = p:read("l"); p:close() end
local TMP = ROOT .. "/lean/.lake/tmp-judge"
-- The test sets. Each has its own folder of cached results, so that two sets never mix.
local SETS = {
  default = { file = ROOT .. "/lean/FermatEra/judge/set.jsonl", cache = TMP },
  codex = { file = ROOT .. "/lean/FermatEra/judge/set-codex.jsonl", cache = TMP .. "/codex" },
}
local URL = os.getenv("JUDGE_URL") or "http://inference:13305/api/v1"
local MODEL = os.getenv("JUDGE_MODEL") or "Qwen4-35B-A3B-GGUF"
local THINK = os.getenv("JUDGE_THINK") ~= "0" -- JUDGE_THINK=0: the model answers without its thinking phase
local TAG = MODEL .. (THINK and "" or "-nothink")
local JUDGES = { "refute", "trivial", "direct", "back" }

local function read(p) local f = io.open(p); if not f then return nil end local s = f:read("a"); f:close(); return s end
local function write(p, s) local f = assert(io.open(p, "w")); f:write(s); f:close() end
local function clock() local p = io.popen("date +%s.%N"); local t = tonumber(p:read("l")); p:close(); return t end
local function sh(cmd) local p = io.popen(cmd .. " 2>&1"); local o = p:read("a"); local _, _, c = p:close(); return o, c end
local function q(s) return "'" .. s:gsub("'", "'\\''") .. "'" end

-- JSON: only what the set and the chat API need.
local function jstr(s)
  return '"' .. s:gsub('[%c"\\]', function(c)
    if c == '"' then return '\\"' elseif c == "\\" then return "\\\\" elseif c == "\n" then return "\\n" end
    return string.format("\\u%04x", c:byte())
  end) .. '"'
end
local function unjson(s)
  return (s:gsub("\\u(%x%x%x%x)", function(h) return utf8.char(tonumber(h, 16)) end)
    :gsub('\\n', "\n"):gsub('\\"', '"'):gsub("\\\\", "\\"))
end
function M.field(line, k) local v = line:match('"' .. k .. '"%s*:%s*"(.-[^\\])"') or line:match('"' .. k .. '"%s*:%s*""') and ""; return v and unjson(v) end

function M.items(text)
  local out = {}
  for l in text:gmatch("[^\n]+") do
    out[#out + 1] = { id = M.field(l, "id"), label = M.field(l, "label"), source = M.field(l, "source"), lean = M.field(l, "lean") }
  end
  return out
end

-- The items, or nil and what is wrong: a missing field, an unknown label, an id used twice.
function M.check_items(items)
  local seen = {}
  for n, it in ipairs(items) do
    local at = "item " .. n .. " (" .. tostring(it.id) .. "): "
    if not (it.id and it.source and it.lean) then return nil, at .. "a field is missing" end
    if it.label ~= "faithful" and it.label ~= "unfaithful" then return nil, at .. "unknown label " .. tostring(it.label) end
    if seen[it.id] then return nil, at .. "this id is used twice" end
    seen[it.id] = true
  end
  return items
end
local function set_of(name) return SETS[name or "default"] or error("no test set " .. tostring(name), 0) end
local function set_items(name)
  local file = set_of(name).file
  local items, why = M.check_items(M.items(assert(read(file), "no set " .. file)))
  return items or error(file .. ": " .. why, 0)
end

-- Takes `--set <name>` out of the arguments: the other arguments and the name (nil: the first set), or nil and a message.
function M.options(args)
  local rest, name, i = {}, nil, 1
  while i <= #args do
    local v = args[i]:match("^%-%-set=(.*)$")
    if args[i] == "--set" then i = i + 1; v = args[i] or "" end
    if v then
      if not SETS[v] then return nil, "no test set '" .. v .. "'; known: codex (without --set: set.jsonl)" end
      name = v
    else rest[#rest + 1] = args[i] end
    i = i + 1
  end
  return rest, name
end

-- The last VERDICT line of a reply, or nil.
function M.verdict(reply)
  local v
  for w in reply:upper():gmatch("VERDICT[%*%s]*:[%*%s]*(%a+)") do v = w end
  if v == "FAITHFUL" then return "faithful" elseif v == "UNFAITHFUL" then return "unfaithful" end
  return nil
end

-- Lean: one file under lean/, warm first (scripts/lean_run.lua).
local lean_run
local function lean(file_under_lean, text)
  lean_run = lean_run or dofile(ROOT .. "/scripts/lean_run.lua")
  write(ROOT .. "/lean/" .. file_under_lean, text)
  local out = lean_run.check(function(c) return sh("cd " .. q(ROOT) .. " && " .. c) end, file_under_lean, 120, "", {})
  return out
end
local function key(it) return it.id:gsub("[^%w_]", "_") end

local judge = {}

function judge.refute(it)
  local C = dofile(ROOT .. "/scripts/centilean.lua")
  local text = "import Mathlib\n" .. it.lean .. " := by\n  sorry\n"
  local rec = C.attack(it.id, text, function(phase, t) return lean(".lake/tmp-judge/refute-" .. key(it) .. "-" .. phase .. ".lean", t) end,
    tonumber(os.getenv("REFUTE_LIMIT") or "24"))
  if rec.outcome == "hit" then return "unfaithful", "refuted by Lean: " .. (rec.range or "") end
  return nil, rec.outcome .. " (" .. tostring(rec.range) .. ")"
end

function judge.trivial(it)
  local tac = "first | (intros; trivial; done) | (intros; simp_all; done) | (intros; omega) | (intros; aesop; done) | decide"
  local out = lean(".lake/tmp-judge/trivial-" .. key(it) .. ".lean",
    "import Mathlib\nset_option maxHeartbeats 100000 in\n" .. it.lean .. " := by\n  " .. tac .. "\n")
  if out and not out:find("error", 1, true) then return "unfaithful", "closed by one cheap tactic: maybe empty" end
  return nil, out and "not closed by cheap tactics" or "Lean did not run"
end

local function chat(messages, max_tokens)
  local parts = {}
  for i, m in ipairs(messages) do parts[i] = '{"role":' .. jstr(m[1]) .. ',"content":' .. jstr(m[2]) .. "}" end
  local body = '{"model":' .. jstr(MODEL) .. ',"temperature":0.2,"max_tokens":' .. (max_tokens or 6000)
    .. (THINK and "" or ',"chat_template_kwargs":{"enable_thinking":false}')
    .. ',"messages":[' .. table.concat(parts, ",") .. "]}"
  local req = TMP .. "/req-" .. (os.getenv("JUDGE_TAG") or "x") .. ".json"
  write(req, body)
  for _ = 1, 5 do
    local out = sh("curl -s -m 900 -H 'Content-Type: application/json' --data-binary @" .. q(req) .. " " .. q(URL .. "/chat/completions"))
    local content = out:match('"content"%s*:%s*"(.-[^\\])"%s*[,}]')
    if content then
      local tokens = tonumber(out:match('"completion_tokens"%s*:%s*(%d+)') or "0")
      return unjson(content), tokens
    end
    io.stderr:write("model did not answer: " .. out:sub(1, 200) .. "\n"); sh("sleep 20")
  end
  return nil
end

local RULES = [[A Lean statement is FAITHFUL when it says what the source says, perhaps in a harmlessly more general
form (for example on all integers where the source speaks of positive numbers, with the needed sign cases). It is
UNFAITHFUL when it is false, when its hypotheses can never hold, when its conclusion is empty or repeats a hypothesis,
or when it states a different fact (a converse, a weaker or a stronger claim than the source).]]

function judge.direct(it)
  local reply, tokens = chat({
    { "system", "You check formalizations of mathematics in Lean 4 and Mathlib. " .. RULES },
    { "user", "Source:\n" .. it.source .. "\n\nLean 4 statement:\n" .. it.lean ..
      "\n\nThink it through briefly, then end with one line: VERDICT: FAITHFUL or VERDICT: UNFAITHFUL." } })
  if not reply then return nil, "no answer" end
  return M.verdict(reply), tokens .. " tokens"
end

function judge.back(it)
  local english, t1 = chat({
    { "system", "You translate Lean 4 and Mathlib statements into precise English." },
    { "user", "Say exactly what this Lean 4 statement asserts, with every hypothesis and edge case, in two or three sentences. Do not guess what it was meant to say.\n\n" .. it.lean } }, 3000)
  if not english then return nil, "no translation" end
  english = english:gsub("<think>.-</think>", "")
  local reply, t2 = chat({
    { "system", "You compare two mathematical statements. " .. RULES:gsub("A Lean statement", "Statement B") },
    { "user", "Statement A (the source):\n" .. it.source .. "\n\nStatement B (an exact English reading of a Lean formalization):\n" .. english ..
      "\n\nDoes B say what A says? Think it through briefly, then end with one line: VERDICT: FAITHFUL or VERDICT: UNFAITHFUL." } })
  if not reply then return nil, "no answer" end
  return M.verdict(reply), (t1 + t2) .. " tokens"
end

-- CriticLean's critic (arXiv 2507.06181, Appendix G), as we reconstructed its template from the paper: the critic
-- returns one JSON object whose "is_assistant_correct" is "Correct" or "Incorrect". JUDGE_MODEL=user.CriticLean-8B.
function judge.criticlean(it)
  local reply, tokens = chat({ { "user", [[Role: Lean & Formal Verification Expert.
Goal: determine whether the Lean theorem statement is an exact and faithful formalization of the mathematical problem.
Do not evaluate or consider the answer or the proof; the proof is omitted.

Mathematical problem:
]] .. it.source .. [[


Lean 4 code:
```lean
]] .. it.lean .. [[ := by sorry
```

Work in five stages: (1) analyse the mathematical assertion; (2) analyse the Lean statement, ignoring the proof;
(3) verify them against each other: semantic alignment, preserved constraints, types, syntax, nothing missing or
unjustified; (4) give a final judgement; (5) confirm its accuracy.
Answer with exactly one JSON object: {"reasons": "<the five stages>", "is_assistant_correct": "[Correct/Incorrect]"}]] } }, 8000)
  if not reply then return nil, "no answer" end
  local v = reply:match('"is_assistant_correct"%s*:%s*"%[?(%a+)%]?"')
  v = v == "Correct" and "faithful" or v == "Incorrect" and "unfaithful" or nil
  return v, tokens .. " tokens"
end

-- Scoring: unfaithful caught (true positives), faithful passed (true negatives), abstentions.
function M.score(items, results)
  local s = { caught = 0, unfaithful = 0, passed = 0, faithful = 0, abstain = 0, alarms = {}, missed = {} }
  for _, it in ipairs(items) do
    local v = results[it.id]
    if it.label == "unfaithful" then
      s.unfaithful = s.unfaithful + 1
      if v == "unfaithful" then s.caught = s.caught + 1 else s.missed[#s.missed + 1] = it.id end
    else
      s.faithful = s.faithful + 1
      if v == "unfaithful" then s.alarms[#s.alarms + 1] = it.id else s.passed = s.passed + 1 end
    end
    if v == nil then s.abstain = s.abstain + 1 end
  end
  return s
end

local function cache_file(j, set)
  local suffix = (j == "direct" or j == "back" or j == "criticlean") and ("-" .. TAG) or ""
  return set_of(set).cache .. "/results-" .. j .. suffix .. ".tsv"
end
local function load(j, set, exact)
  local r, info = {}, {}
  for l in (read(exact and (set_of(set).cache .. "/results-" .. j .. ".tsv") or cache_file(j, set)) or ""):gmatch("[^\n]+") do
    local id, v, secs, note = l:match("^([^\t]*)\t([^\t]*)\t([^\t]*)\t(.*)$")
    if id then r[id] = v ~= "-" and v or nil; info[id] = { secs = tonumber(secs), note = note } end
  end
  return r, info
end

local function run(names, set)
  local items = set_items(set)
  sh("mkdir -p " .. q(set_of(set).cache))
  for _, j in ipairs(names) do
    local _, info = load(j, set)
    local f = assert(io.open(cache_file(j, set), "a"))
    local done, t0 = 0, clock()
    for _, it in ipairs(items) do
      if not info[it.id] then
        local t = clock()
        local v, note = judge[j](it)
        if note == "no answer" or note == "no translation" then
          -- The model was not there: record nothing, so that a later run judges this item.
          f:close(); print(j .. ": the model did not answer; stopped, " .. done .. " judged"); os.exit(3)
        end
        f:write(it.id, "\t", v or "-", "\t", string.format("%.2f", clock() - t), "\t", (note or ""):gsub("[\t\n]", " "), "\n"); f:flush()
        done = done + 1
        io.write(string.format("%-8s %-16s %-10s %6.1f s  %s\n", j, it.id, v or "abstain", clock() - t, note or ""))
      end
    end
    f:close()
    print(string.format("%s: %d judged in %.1f s", j, done, clock() - t0))
  end
end

-- Every judge's score on one set (nil: the first), the vote and the union, as data (for `report` and scripts/fermat_status.lua).
function M.summary(set)
  local items = set_items(set)
  local out = { items = #items, rows = {} }
  local all, complete = {}, {}
  for f in sh("ls " .. q(set_of(set).cache)):gmatch("results%-([%w_.-]+)%.tsv") do
    local r, info = load(f, set, true)
    local n, secs = 0, 0
    for _, i in pairs(info) do n = n + 1; secs = secs + (i.secs or 0) end
    if n > 0 then
      local row = M.score(items, r)
      row.judge, row.judged, row.seconds, row.partial = f, n, secs, n < #items
      row.kind = f:match("^ext%-") and "cloud" or (f == "refute" or f == "trivial") and "lean" or "model"
      out.rows[#out.rows + 1] = row
      if row.kind == "model" and not row.partial then complete[#complete + 1] = r end
      if row.kind ~= "cloud" then for id, v in pairs(r) do if v == "unfaithful" then all[id] = "unfaithful" end end end
      if f == "refute" then out.refuted = r end
    end
  end
  -- The vote: a Lean refutation, or every complete local model judge, says unfaithful.
  local vote = {}
  for _, it in ipairs(items) do
    local k = 0
    for _, r in ipairs(complete) do if r[it.id] == "unfaithful" then k = k + 1 end end
    if (out.refuted or {})[it.id] == "unfaithful" or (#complete > 0 and k == #complete) then vote[it.id] = "unfaithful" end
  end
  out.vote = M.score(items, vote); out.vote.models = #complete
  out.any = M.score(items, all)
  out.refuted = nil
  return out
end

local function report(set)
  local S = M.summary(set)
  if set and set ~= "default" then print("test set: " .. set .. ", " .. S.items .. " items") end
  local line = "%-34s %3d of %-3d %3d of %-3d %-8s %-8s  alarms: %s; missed: %s"
  print(string.format("%-34s %-9s %-9s %-8s %-8s  %s", "judge", "caught", "passed", "abstain", "seconds", "false alarms / missed"))
  for _, r in ipairs(S.rows) do
    print(string.format(line, r.judge .. (r.partial and (" (partial: " .. r.judged .. ")") or ""), r.caught, r.unfaithful, r.passed,
      r.faithful, tostring(r.abstain), string.format("%.1f", r.seconds), table.concat(r.alarms, " "), #r.missed .. ""))
  end
  local v, a = S.vote, S.any
  print(string.format(line, "vote (refute, or all " .. v.models .. " models)", v.caught, v.unfaithful, v.passed, v.faithful, "", "",
    table.concat(v.alarms, " "), table.concat(v.missed, " ")))
  print(string.format(line, "any (local only; ext- not counted)", a.caught, a.unfaithful, a.passed, a.faithful, "", "",
    table.concat(a.alarms, " "), table.concat(a.missed, " ")))
end

local function self_test()
  local its = M.items('{"id":"a","label":"faithful","source":"S \\"q\\"","lean":"theorem t : 1 = 1","why":"w"}\n'
    .. '{"id":"b","label":"unfaithful","source":"S","lean":"theorem t : 1 = 2","why":"w"}\n')
  assert(#its == 2 and its[1].source == 'S "q"' and its[2].lean == "theorem t : 1 = 2", "items")
  assert(('{"is_assistant_correct": "Incorrect"}'):match('"is_assistant_correct"%s*:%s*"%[?(%a+)%]?"') == "Incorrect", "critic")
  assert(M.verdict("so...\nVERDICT: UNFAITHFUL") == "unfaithful" and M.verdict("**Verdict:** Faithful") == "faithful"
    and M.verdict("VERDICT: **FAITHFUL**") == "faithful" and M.verdict("no") == nil, "verdict")
  local s = M.score(its, { a = "unfaithful", b = "unfaithful" })
  assert(s.caught == 1 and s.passed == 0 and s.alarms[1] == "a", "score")
  -- Test sets: spaces after the colons, the options, and results that stay apart.
  local sp = M.items('{"id": "c", "source": "say \\"label\\": \\"faithful\\"", "lean": "theorem t : 1 = 2", "label": "unfaithful", "why": "w"}\n')
  assert(#sp == 1 and sp[1].id == "c" and sp[1].label == "unfaithful" and sp[1].source == 'say "label": "faithful"', "spaces")
  assert(M.check_items(its) and not M.check_items({ its[1], its[1] }), "an id used twice")
  assert(not M.check_items({ { id = "x", source = "S", lean = "L", label = "maybe" } }), "an unknown label")
  local first, codex, ids = set_items(), set_items("codex"), {}
  local count = { faithful = 0, unfaithful = 0 }
  for _, it in ipairs(codex) do count[it.label] = count[it.label] + 1; ids[it.id] = it.label end
  assert(#codex == 40 and count.faithful == 20 and count.unfaithful == 20, "the codex set")
  assert(ids["cx-01"] == "unfaithful" and ids["cx-04"] == "faithful" and ids["cx-40"] == "faithful", "codex labels")
  for _, it in ipairs(first) do assert(not ids[it.id], "an id in both sets: " .. it.id) end
  local rest, name = M.options({ "run", "--set", "codex", "refute" })
  assert(name == "codex" and #rest == 2 and rest[2] == "refute", "--set")
  assert(select(2, M.options({ "report", "--set=codex" })) == "codex", "--set=")
  assert(select(2, M.options({ "report" })) == nil and not M.options({ "--set", "nope" }) and not M.options({ "--set" }), "--set, bad names")
  assert(not pcall(M.summary, "nope"), "summary of an unknown set")
  assert(cache_file("refute") == TMP .. "/results-refute.tsv" and cache_file("direct") == TMP .. "/results-direct-" .. TAG .. ".tsv", "first cache")
  assert(cache_file("refute", "codex") == TMP .. "/codex/results-refute.tsv", "codex cache")
  assert(M.summary().items == #first and M.summary("codex").items == 40, "summary")
  print("ok: judge self-test")
end

if arg and arg[0] and arg[0]:match("judge%.lua$") then
  local args, set = M.options(arg)
  if not args then io.stderr:write("judge.lua: " .. set .. "\n"); os.exit(2) end
  if args[1] == "--self-test" then self_test()
  elseif args[1] == "report" then report(set)
  elseif args[1] == "import" and args[2] and args[3] then
    -- An outside judge's verdicts: `id<TAB>faithful|unfaithful<TAB>reason`; with a map `blind<TAB>id`, blind ids.
    local map = {}
    for l in (read(args[4] or "") or ""):gmatch("[^\n]+") do local b, id = l:match("^(%S+)\t(%S+)$"); if b then map[b] = id end end
    -- Verdicts on another set are refused: they must not land in this one's results.
    local other = {}
    for name in pairs(SETS) do
      if name ~= (set or "default") then for _, it in ipairs(set_items(name)) do other[it.id] = name end end
    end
    local out, n = {}, 0
    for l in assert(read(args[3]), "cannot read " .. args[3]):gmatch("[^\n]+") do
      local id, v, why = l:match("^(%S+)\t(%a+)\t?(.*)$")
      if id then
        local o = other[map[id] or id]
        if o then io.stderr:write("judge.lua: " .. (map[id] or id) .. " belongs to the set '" .. o .. "'; nothing imported\n"); os.exit(2) end
        n = n + 1
        out[#out + 1] = (map[id] or id) .. "\t" .. ((v == "faithful" or v == "unfaithful") and v or "-") .. "\t0\t" .. why:gsub("\t", " ")
      end
    end
    local cache = set_of(set).cache
    sh("mkdir -p " .. q(cache)); write(cache .. "/results-ext-" .. args[2] .. ".tsv", table.concat(out, "\n") .. "\n")
    print("imported " .. n .. " verdicts as ext-" .. args[2])
  elseif args[1] == "run" then
    local names = {}
    for i = 2, #args do assert(judge[args[i]], "no judge " .. args[i]); names[#names + 1] = args[i] end
    run(#names > 0 and names or JUDGES, set)
  else io.stderr:write("usage: judge.lua run [judge ...] | report | import <name> <tsv> [map] | --self-test   (--set codex: the second test set)\n"); os.exit(2) end
end
return M
