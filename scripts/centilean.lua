#!/usr/bin/env lua
-- CentiLEAN, first small version: a record of the local proof swarm's search, in counts.
--
--   lua scripts/centilean.lua view              the Recorded block: counts only
--   lua scripts/centilean.lua advise            one advice per goal, then the order `pick` gives
--   lua scripts/centilean.lua attack [--all] [file ...]   try to refute open lemmas before a prover is paid
--   lua scripts/centilean.lua self-test         replay vectors and unit tests; needs no Lean and no model
--
-- Options: --budget N (tokens; none is registered by the swarm), --cap N (failed attempts per lemma, 20).
--
-- The rules are those of lean/CentiLean/Core.lean (sections 11 to 13) and
-- openspec/changes/proof-provenance/centilean.md (sections 4 to 6):
--   * a goal is an OR over plans, a plan an AND over lemmas; a refuted plan stays listed;
--   * closed lemmas are counted once per lemma id, whoever reuses them;
--   * only a Lean-checked refutation is a blunder; a computed counterexample is a suspect;
--   * `advise` gives one of seven answers; `pick` takes the least estimate + failed attempts, first on a tie.
--
-- How the swarm's files are read (lean/journal/swarm-1, lean/.lake/tmp-swarm):
--   * goals: the lemmas in lemmas.txt; a goal's statement is its own lemma id;
--   * a plan: an outline that try_sketch accepted (sketches.txt), whose lemmas are its gaps; a goal proved
--     directly also has the one-lemma plan {goal}, closed. A direct attempt that fails is a failed attempt
--     to write a plan, so a goal with no outline and no proof "needs a plan";
--   * an outline marked `.failed` by the swarm (its parts did not fit) is "dropped": not alive, not refuted;
--   * failed attempts: records with result "failed" (not "dropped", "sketched" or "service");
--   * effort: the tokens of all records.
-- Estimate for `pick` (section 13, question 5, the first option): the number of open lemmas of the plan the
-- lemma belongs to (its plan's proof number with unit weights); 1 for a goal that needs a plan. It is cheap and
-- says nothing about difficulty; fairness holds for every estimate. Ties go to the earlier lemma in
-- lemmas.txt, which the planner ordered easiest first.
--
-- Attack results go to lean/.lake/tmp-centilean/attacks.tsv (lemma id, kind, range, outcome): no proof text.
local ROOT = arg and arg[0] and arg[0]:match("^(.*)/scripts/[^/]+$") or "."
if not ROOT:match("^/") then local p = io.popen("cd '" .. ROOT .. "' && pwd"); ROOT = p:read("l"); p:close() end
local DIR = os.getenv("CENTILEAN_DIR") or "lean/journal/swarm-1"
local TMP = os.getenv("CENTILEAN_SWARM_TMP") or "lean/.lake/tmp-swarm"
local OWN = "lean/.lake/tmp-centilean"

local M = {}

---------------------------------------------------------------------------------------------------------------
-- 1. The model: Core.lean, sections 11 to 13
---------------------------------------------------------------------------------------------------------------
-- Facts: "todo" (also when absent), "suspect", "closed", "refuted".
local function fact(f, i) return f[i] or "todo" end

-- A plan is a list of lemma ids: proved when all are closed, refuted when one is refuted, else alive.
function M.planVal(f, plan)
  local all = true
  for _, i in ipairs(plan) do
    local x = fact(f, i)
    if x == "refuted" then return "refuted" end
    if x ~= "closed" then all = false end
  end
  return all and "proved" or "unknown"
end

-- goal = { stmt = id, plans = { {ids...}, ... } }
function M.goalStatus(f, g)
  if fact(f, g.stmt) == "refuted" then return "statementRefuted" end
  for _, p in ipairs(g.plans) do if M.planVal(f, p) == "proved" then return "proved" end end
  for _, p in ipairs(g.plans) do if M.planVal(f, p) == "unknown" then return "working" end end
  return "needsPlan"
end

local function member(l, x) for _, y in ipairs(l) do if y == x then return true end end return false end
local function count(l, pred) local n = 0; for _, x in ipairs(l) do if pred(x) then n = n + 1 end end return n end

function M.usedLive(f, g, i)
  for _, p in ipairs(g.plans) do if M.planVal(f, p) ~= "refuted" and member(p, i) then return true end end
  return false
end

-- run = { facts, goal, reg (each id once), attempts (id -> failed), spent, budget (nil: none registered), cap }
function M.coreView(s)
  local f, g = s.facts, s.goal
  local function closed(i) return fact(f, i) == "closed" end
  local failed = 0
  for _, i in ipairs(s.reg) do failed = failed + (s.attempts[i] or 0) end
  return {
    status = M.goalStatus(f, g),
    closed = count(s.reg, closed),
    live = count(s.reg, function(i) return closed(i) and M.usedLive(f, g, i) end),
    idle = count(s.reg, function(i) return closed(i) and not M.usedLive(f, g, i) end),
    openLive = count(s.reg, function(i) return fact(f, i) == "todo" and M.usedLive(f, g, i) end),
    suspects = count(s.reg, function(i) return fact(f, i) == "suspect" end),
    plansAlive = count(g.plans, function(p) return M.planVal(f, p) == "unknown" end),
    plansRefuted = count(g.plans, function(p) return M.planVal(f, p) == "refuted" end),
    blunders = count(s.reg, function(i) return fact(f, i) == "refuted" end),
    failed = failed, spent = s.spent, budget = s.budget,
  }
end

-- The least key, the first one on a tie (Core's `best`).
function M.best(key, ids)
  local b
  for _, i in ipairs(ids) do if b == nil or key(i) < key(b) then b = i end end
  return b
end
function M.key(est, att, i) return est(i) + (att[i] or 0) end
function M.pickCore(est, att, ids) return M.best(function(i) return M.key(est, att, i) end, ids) end

function M.candidates(s)
  local out = {}
  for _, i in ipairs(s.reg) do
    if fact(s.facts, i) == "todo" and M.usedLive(s.facts, s.goal, i) and (s.attempts[i] or 0) < s.cap then out[#out + 1] = i end
  end
  return out
end
function M.suspectsOf(s)
  local out = {}
  for _, i in ipairs(s.reg) do if fact(s.facts, i) == "suspect" and M.usedLive(s.facts, s.goal, i) then out[#out + 1] = i end end
  return out
end

-- The seven answers of section 6. Returns { what = ..., id = ... }.
function M.adviseCore(est, s)
  local st = M.goalStatus(s.facts, s.goal)
  if st == "proved" then return { what = "handToChecker" } end
  if st == "statementRefuted" then return { what = "statementSuspect" } end
  if s.budget and s.budget <= s.spent then return { what = "budgetSpent" } end
  if st == "needsPlan" then return { what = "writePlan" } end
  local sus = M.suspectsOf(s)
  if sus[1] then return { what = "settle", id = sus[1] } end
  local i = M.pickCore(est, s.attempts, M.candidates(s))
  if i then return { what = "work", id = i } end
  return { what = "replan" }
end

M.SAY = {
  handToChecker = "hand to the checker", statementSuspect = "statement suspect", writePlan = "write a plan",
  budgetSpent = "stop: budget spent", settle = "settle it first", work = "work on", replan = "replan",
}

---------------------------------------------------------------------------------------------------------------
-- 2. The swarm's files
---------------------------------------------------------------------------------------------------------------
local function q(s) return "'" .. tostring(s):gsub("'", "'\\''") .. "'" end
local function run(cmd)
  local p = io.popen("cd " .. q(ROOT) .. " && { " .. cmd .. "\n}; echo \"rc=$?\""); local s = p:read("a"); p:close()
  local body, rc = s:match("^(.*)rc=(%d+)%s*$")
  return body or s, tonumber(rc) or 1
end
local function path(p) return p:match("^/") and p or (ROOT .. "/" .. p) end
local function read(p) local f = io.open(path(p)); if not f then return nil end; local s = f:read("a"); f:close(); return s end
local function write(p, s) local f = assert(io.open(path(p), "w")); f:write(s); f:close() end
local function exists(p) local f = io.open(path(p)); if f then f:close() end; return f ~= nil end
local function name_of(p) return p:match("([^/]+/[^/]+)%.lean$") end
local function key_of(id) return (id:gsub("/", "__")) end
M.name_of = name_of

-- The attack store: the strongest outcome per lemma wins (a hit is final).
local RANK = { hit = 5, suspect = 4, survived = 3, ["not computable"] = 2, ["not attacked"] = 1 }
function M.read_attacks(text)
  local out = {}
  for line in (text or ""):gmatch("[^\n]+") do
    local id, kind, range, outcome = line:match("^([^\t]+)\t([^\t]*)\t([^\t]*)\t([^\t]+)")
    if id and RANK[outcome] and (not out[id] or RANK[outcome] >= RANK[out[id].outcome]) then
      out[id] = { kind = kind, range = range, outcome = outcome }
    end
  end
  return out
end

-- Everything `view` needs, as plain data, so that tests can build one by hand.
function M.snapshot(opts)
  opts = opts or {}
  local snap = { goals = {}, paths = {}, sketches = {}, solved = {}, records = {}, budget = opts.budget, cap = opts.cap or 20 }
  for l in (read(DIR .. "/lemmas.txt") or ""):gmatch("[^\n]+") do
    if not l:match("^#") then local id = name_of(l); snap.goals[#snap.goals + 1] = id; snap.paths[id] = l end
  end
  local plan_index = {}
  for line in (read(DIR .. "/plans.jsonl") or ""):gmatch("[^\n]+") do
    local id = line:match('"id"%s*:%s*"([^"]+)"')
    local parent = line:match('"parent"%s*:%s*"([^"]+)"')
    local entries = line:match('"gaps"%s*:%s*%[([^%]]*)%]')
    if id and parent and entries then
      local gaps = {}
      for gap in entries:gmatch('"([^"]+)"') do gaps[#gaps + 1] = gap end
      local pos = plan_index[id] or (#snap.sketches + 1)
      snap.sketches[pos] = {
        id = id, parent = parent, gaps = gaps, dropped = line:match('"dropped"%s*:%s*true') ~= nil,
      }
      plan_index[id] = pos
    end
  end
  for line in (read(TMP .. "/sketches.txt") or ""):gmatch("[^\n]+") do
    local sid, parent, n = line:match("^(%S+)\t(%S+)\t(%d+)$")
    if sid then
      local gaps = {}
      for k = 1, tonumber(n) do
        local p = TMP .. "/sub/" .. sid .. "." .. k .. ".lean"
        gaps[k] = name_of(p); snap.paths[gaps[k]] = p
      end
      local pos = plan_index[sid] or (#snap.sketches + 1)
      snap.sketches[pos] = { id = sid, parent = name_of(parent), gaps = gaps,
        dropped = (plan_index[sid] and snap.sketches[pos].dropped) or exists(TMP .. "/sketch/" .. sid .. ".failed") }
    end
  end
  for line in (read(DIR .. "/attempts.jsonl") or ""):gmatch("[^\n]+") do
    local r = { lemma = line:match('"lemma":"([^"]*)"'), worker = line:match('"worker":"([^"]*)"'),
      result = line:match('"result":"([^"]*)"'), tokens = tonumber(line:match('"tokens":(%d+)')) or 0 }
    if r.lemma then snap.records[#snap.records + 1] = r; if r.result == "proved" then snap.solved[r.lemma] = true end end
  end
  for id in pairs(snap.paths) do if exists(TMP .. "/solved/" .. key_of(id) .. ".lean") then snap.solved[id] = true end end
  snap.attacks = M.read_attacks(read(OWN .. "/attacks.tsv"))
  return snap
end

---------------------------------------------------------------------------------------------------------------
-- 3. view, advise, pick
---------------------------------------------------------------------------------------------------------------
-- The state: facts, every node's plans, failed attempts by lemma and by worker, effort.
function M.view(snap)
  local v = { goals = {}, plans = {}, dropped = {}, facts = {}, attempts = {}, by_worker = {}, reg = {},
    spent = 0, orphan_attempts = 0, budget = snap.budget, cap = snap.cap or 20, attacks = snap.attacks or {}, conflicts = {} }
  local seen = {}
  local function register(id) if not seen[id] then seen[id] = true; v.reg[#v.reg + 1] = id end end
  for _, g in ipairs(snap.goals) do register(g) end
  for _, sk in ipairs(snap.sketches) do
    register(sk.parent); for _, gp in ipairs(sk.gaps) do register(gp) end
    v.plans[sk.parent] = v.plans[sk.parent] or {}
    v.dropped[sk.parent] = v.dropped[sk.parent] or {}
    local list = sk.dropped and v.dropped[sk.parent] or v.plans[sk.parent]
    list[#list + 1] = sk.gaps
  end
  for _, id in ipairs(v.reg) do
    local a = v.attacks[id]
    if snap.solved[id] then
      v.facts[id] = "closed"
      if a and a.outcome == "hit" then v.conflicts[#v.conflicts + 1] = id end
      -- A lemma proved directly is a one-lemma plan, closed. (An assembled outline is proved already.)
      v.plans[id] = v.plans[id] or {}
      table.insert(v.plans[id], { id })
    elseif a and a.outcome == "hit" then v.facts[id] = "refuted"
    elseif a and a.outcome == "suspect" then v.facts[id] = "suspect"
    else v.facts[id] = "todo" end
  end
  for _, r in ipairs(snap.records) do
    local prover_attempt = r.worker ~= "assembler" and r.result ~= "dropped" and r.result ~= "sketched"
    if prover_attempt then v.spent = v.spent + r.tokens end
    if not seen[r.lemma] then
      v.orphan_attempts = v.orphan_attempts + 1
    elseif prover_attempt and r.result == "failed" then
      v.attempts[r.lemma] = (v.attempts[r.lemma] or 0) + 1
      v.by_worker[r.lemma] = v.by_worker[r.lemma] or {}
      v.by_worker[r.lemma][r.worker] = (v.by_worker[r.lemma][r.worker] or 0) + 1
    end
  end
  for _, g in ipairs(snap.goals) do v.goals[#v.goals + 1] = g end
  return v
end

-- A node's goal: its statement and its plans (dropped outlines left out; they are counted apart).
local function goal_of(v, id) return { stmt = id, plans = v.plans[id] or {} } end
-- The lemma ids under a node: itself, its plans' lemmas, and theirs.
local function reg_of(v, id, out, seen)
  out, seen = out or {}, seen or {}
  if seen[id] then return out end
  seen[id] = true; out[#out + 1] = id
  for _, p in ipairs(v.plans[id] or {}) do for _, i in ipairs(p) do reg_of(v, i, out, seen) end end
  for _, p in ipairs(v.dropped[id] or {}) do for _, i in ipairs(p) do reg_of(v, i, out, seen) end end
  return out
end
local function run_of(v, id)
  return { facts = v.facts, goal = goal_of(v, id), reg = reg_of(v, id), attempts = v.attempts,
    spent = v.spent, budget = v.budget, cap = v.cap }
end

-- The estimate: open lemmas of the smallest living plan of `id`'s parent that uses it; 1 for a goal.
local function estimator(v)
  local parent_plans = {}
  for parent, plans in pairs(v.plans) do
    for _, p in ipairs(plans) do for _, i in ipairs(p) do
      if i ~= parent then parent_plans[i] = parent_plans[i] or {}; table.insert(parent_plans[i], p) end
    end end
  end
  return function(i)
    local e
    for _, p in ipairs(parent_plans[i] or {}) do
      if M.planVal(v.facts, p) == "unknown" then
        local n = count(p, function(j) return fact(v.facts, j) ~= "closed" end)
        if not e or n < e then e = n end
      end
    end
    return e or 1
  end
end

function M.advise(v, id)
  local a = M.adviseCore(estimator(v), run_of(v, id))
  -- A lemma to work on that has a living outline of its own: its advice is that outline's.
  local depth = 0
  while a.what == "work" and M.goalStatus(v.facts, goal_of(v, a.id)) == "working" and depth < 4 do
    local inner = M.adviseCore(estimator(v), run_of(v, a.id))
    if inner.what ~= "work" and inner.what ~= "settle" then break end
    a, depth = inner, depth + 1
  end
  return a
end

-- The order in which open work should be done: items { id, kind = "plan" | "lemma", goal, est, failed, key },
-- sorted by key, earlier in lemmas.txt first on a tie. The first item is Core's `pick` over these candidates.
function M.pick(v)
  if v.budget and v.budget <= v.spent then return {} end
  local est, items, seen = estimator(v), {}, {}
  local function add(id, kind, goal)
    if seen[id] or (v.attempts[id] or 0) >= v.cap then return end
    seen[id] = true
    items[#items + 1] = { id = id, kind = kind, goal = goal, est = est(id), failed = v.attempts[id] or 0, pos = #items + 1 }
  end
  local function walk(id, goal, depth)
    local s = run_of(v, id)
    local st = M.goalStatus(v.facts, s.goal)
    if st == "needsPlan" then add(id, "plan", goal)
    elseif st == "working" and not M.suspectsOf(s)[1] then
      for _, i in ipairs(M.candidates(s)) do
        if i ~= id then
          if depth < 4 and v.plans[i] and M.goalStatus(v.facts, goal_of(v, i)) == "working" then walk(i, goal, depth + 1)
          else add(i, "lemma", goal) end
        end
      end
    end
  end
  for _, g in ipairs(v.goals) do walk(g, g, 0) end
  for _, it in ipairs(items) do it.key = it.est + it.failed end
  table.sort(items, function(a, b) if a.key ~= b.key then return a.key < b.key end return a.pos < b.pos end)
  return items
end

-- Counts over every goal at once; closed lemmas once per id.
function M.recorded(v)
  local r = { proved = 0, working = 0, needsPlan = 0, statementRefuted = 0, closed = 0, live = 0, idle = 0, open = 0,
    suspect = 0, plansProved = 0, plansAlive = 0, plansRefuted = 0, plansDropped = 0, blunders = 0, failed = 0,
    spent = v.spent, budget = v.budget, cap = v.cap, attacks = { hit = 0, suspect = 0, survived = 0, ["not computable"] = 0, ["not attacked"] = 0 } }
  local live = {}
  for _, g in ipairs(v.goals) do
    local st = M.goalStatus(v.facts, goal_of(v, g)); r[st] = r[st] + 1
  end
  for _, id in ipairs(v.reg) do
    local goalplans = {}
    for _, p in ipairs(v.plans[id] or {}) do
      -- A gap proved directly has the plan {itself}; only a goal's is counted as a plan written.
      if not (#p == 1 and p[1] == id) or member(v.goals, id) then goalplans[#goalplans + 1] = p end
    end
    for _, p in ipairs(goalplans) do
      local pv = M.planVal(v.facts, p)
      if pv == "proved" then r.plansProved = r.plansProved + 1 elseif pv == "unknown" then r.plansAlive = r.plansAlive + 1
      else r.plansRefuted = r.plansRefuted + 1 end
      if pv ~= "refuted" then for _, i in ipairs(p) do if i ~= id then live[i] = true end end end
    end
    r.plansDropped = r.plansDropped + #(v.dropped[id] or {})
  end
  local goalset = {}
  for _, g in ipairs(v.goals) do goalset[g] = true end
  for _, id in ipairs(v.reg) do
    local x = fact(v.facts, id)
    if x == "closed" then
      r.closed = r.closed + 1
      -- A goal is used by the plan above it (lemmas.txt): live while it is listed.
      if live[id] or goalset[id] then r.live = r.live + 1 else r.idle = r.idle + 1 end
    elseif x == "refuted" then r.blunders = r.blunders + 1
    elseif x == "suspect" then r.suspect = r.suspect + 1
    elseif live[id] or goalset[id] then r.open = r.open + 1 end
    r.failed = r.failed + (v.attempts[id] or 0)
    if x ~= "closed" and (live[id] or goalset[id]) then
      local a = v.attacks[id]
      local o = a and a.outcome or "not attacked"
      r.attacks[o] = r.attacks[o] + 1
    end
  end
  return r
end

local function n(x) local s = tostring(x); return (s:reverse():gsub("(%d%d%d)", "%1,"):reverse():gsub("^,", "")) end
function M.print_recorded(v, out)
  out = out or io.write
  local r = M.recorded(v)
  out(("Recorded   Goals: %d proved, %d working, %d need a plan, %d statement suspect.\n")
    :format(r.proved, r.working, r.needsPlan, r.statementRefuted))
  out(("           Lemmas closed: %d (%d used by a current plan, %d idle). Open: %d. Suspect: %d.\n")
    :format(r.closed, r.live, r.idle, r.open, r.suspect))
  out(("           Plans: %d proved, %d open, %d refuted, %d dropped. Refuted lemmas so far: %d.\n")
    :format(r.plansProved, r.plansAlive, r.plansRefuted, r.plansDropped, r.blunders))
  out(("           %s tokens used%s. %d failed attempts (cap %d per lemma).\n")
    :format(n(r.spent), r.budget and (" of " .. n(r.budget)) or ", no budget registered", r.failed, r.cap))
  out(("           Orphan attempts: %d.\n"):format(v.orphan_attempts))
  local a = r.attacks
  out(("Attacks    on unclosed lemmas: %d refuted, %d suspect, %d searched and nothing found, %d could not be searched, %d not searched.\n")
    :format(a.hit, a.suspect, a.survived, a["not computable"], a["not attacked"]))
  if #v.conflicts > 0 then out("WARNING    a lemma is both closed and refuted: " .. table.concat(v.conflicts, ", ") .. "\n") end
end

function M.print_advice(v, out)
  out = out or io.write
  for _, g in ipairs(v.goals) do
    local a = M.advise(v, g)
    local failed = v.attempts[g] or 0
    local text = M.SAY[a.what] .. (a.id and (" " .. a.id) or "")
    if a.what == "writePlan" then text = text .. (" (%d failed attempts at this goal, cap %d)"):format(failed, v.cap) end
    if a.what == "work" then text = text .. (" (%d failed attempts)"):format(v.attempts[a.id] or 0) end
    out(("%-40s %s\n"):format(g, text))
  end
  local order = M.pick(v)
  out("\npick (estimate: open lemmas of the lemma's plan, 1 for a goal that needs a plan; key = estimate + failed attempts)\n")
  for k, it in ipairs(order) do
    out(("%2d. %-44s %-6s key %d = %d + %d\n"):format(k, it.id, it.kind, it.key, it.est, it.failed))
  end
  if #order == 0 then out("    nothing: every candidate is closed, at its cap, suspect or the budget is spent\n") end
end

---------------------------------------------------------------------------------------------------------------
-- 4. The adversary: section 5, steps 1 to 3
---------------------------------------------------------------------------------------------------------------
-- Split a Lean file at the lemma that still ends in `sorry`: head, statement, tail.
function M.split_file(text)
  local a, b = text:find(":= by\n  sorry\n", 1, true)
  if not a then return nil, "no open lemma" end
  local start
  for s in text:sub(1, a):gmatch("()\ntheorem ") do start = s end
  if not start then return nil, "no theorem" end
  local head, prefix = text:sub(1, start), ""
  -- A docstring right before the lemma belongs to it: leave it out (only the last one, and only if it ends there).
  -- `open ... in` before it applies to the lemma: it goes before each command of the attack.
  for _ = 1, 4 do
    local doc
    for s in head:gmatch("()\n/%-%-") do doc = s end
    local open_in = head:match("()\nopen [^\n]* in\n$")
    if doc and head:sub(doc):match("^\n/%-%-.-%-/\n$") and not head:sub(doc + 4, -5):find("-/", 1, true) then head = head:sub(1, doc)
    elseif open_in then prefix = head:sub(open_in + 1) .. prefix; head = head:sub(1, open_in)
    else break end
  end
  return head, text:sub(start + 1, a - 1), text:sub(b + 1), prefix
end

local OPEN = { ["("] = ")", ["{"] = "}", ["["] = "]", ["⦃"] = "⦄" }
-- `theorem name binders : conclusion` into its parts. Binders: { open, names, type, raw }.
function M.parse_statement(st)
  local name, rest = st:match("^%s*theorem%s+(%S+)(.*)$")
  if not name then return nil, "not a theorem" end
  local binders, i = {}, 1
  while true do
    local ws = rest:match("^%s*", i); i = i + #ws
    local c = rest:sub(i, i)
    local opener = OPEN[c] and c or (rest:sub(i, i + 2) == "⦃" and "⦃")
    if not opener then break end
    local depth, j = 0, i
    while j <= #rest do
      local ch = rest:sub(j, j)
      local three = rest:sub(j, j + 2)
      if ch == "(" or ch == "[" or ch == "{" or three == "⦃" then depth = depth + 1
      elseif ch == ")" or ch == "]" or ch == "}" or three == "⦄" then depth = depth - 1 end
      if depth == 0 then break end
      j = j + ((three == "⦃" or three == "⦄") and 3 or 1)
    end
    if depth ~= 0 then return nil, "unbalanced binder" end
    local close = (rest:sub(j, j + 2) == "⦄") and 3 or 1
    local raw = rest:sub(i, j + close - 1)
    local inner = raw:sub(#opener + 1, #raw - close)
    local names, ty = inner:match("^%s*([^:]-)%s*:%s*(.-)%s*$")
    local list = {}
    if names then for w in names:gmatch("%S+") do list[#list + 1] = w end end
    binders[#binders + 1] = { open = opener, names = list, type = ty or inner, raw = raw }
    i = j + close
  end
  local concl = rest:match("^%s*:%s*(.-)%s*$", i)
  if not concl then return nil, "no conclusion" end
  return { name = name, binders = binders, concl = concl }
end

-- Values tried, smallest first.
local VALUES = {
  nat = { "0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "12" },
  int = { "0", "1", "-1", "2", "-2", "3", "-3", "5", "-5", "10" },
  rat = { "0", "1", "-1", "1/2", "-1/2", "2", "-2", "1/3", "3/2", "3" },
}
local TYPE = { ["ℕ"] = "nat", Nat = "nat", ["ℤ"] = "int", Int = "int", ["ℚ"] = "rat", Rat = "rat" }
local function numeric(ty)
  ty = ty:gsub("^%s+", ""):gsub("%s+$", "")
  if TYPE[ty] then return TYPE[ty], VALUES[TYPE[ty]] end
  local k = ty:match("^Fin%s+(%d+)$") or ty:match("^Fin%s+%((%d+)%)$")
  if k and tonumber(k) >= 1 then
    local vals = {}
    for x = 0, math.min(tonumber(k), 12) - 1 do vals[#vals + 1] = tostring(x) end
    return "fin", vals
  end
end
local function plain_name(w) return w:match("^[%a_\128-\255][%w_'\128-\255]*$") and not w:find("✝", 1, true) end

-- The numeric variables (ℕ, ℤ, ℚ, Fin of a numeral) and everything else.
function M.variables(parsed)
  local vars, rest = {}, {}
  for _, b in ipairs(parsed.binders) do
    local kind, vals
    if b.open == "(" or b.open == "{" then kind, vals = numeric(b.type) end
    local ok = kind and #b.names > 0
    if ok then for _, w in ipairs(b.names) do if not plain_name(w) then ok = false end end end
    if ok then for _, w in ipairs(b.names) do vars[#vars + 1] = { name = w, type = b.type, kind = kind, values = vals } end
    else rest[#rest + 1] = b.raw end
  end
  return vars, rest
end

-- At most `limit` tuples of value indices, smallest sum first.
function M.instances(vars, limit)
  local out, total = {}, 0
  for _, x in ipairs(vars) do total = total + #x.values - 1 end
  for s = 0, total do
    local function fill(k, left, acc)
      if #out >= limit then return end
      if k > #vars then if left == 0 then out[#out + 1] = { table.unpack(acc) } end return end
      for v = 1, math.min(#vars[k].values, left + 1) do acc[k] = v; fill(k + 1, left - (v - 1), acc) end
      acc[k] = nil
    end
    fill(1, s, {})
    if #out >= limit then break end
  end
  return out
end

local function forall(parsed, rest)
  if #rest == 0 then return "(" .. parsed.concl .. ")" end
  return "(∀ " .. table.concat(rest, " ") .. ", " .. parsed.concl .. ")"
end
local function value(x, v) return "(" .. x.values[v] .. " : " .. x.type .. ")" end

-- Phase 1: compute each instance (`#eval decide`), and `plausible` with three seeds when every variable is in ℕ
-- and the conclusion has no ∃.
function M.search_file(head, parsed, vars, rest, inst, tail, prefix)
  prefix = prefix or ""
  local lams = {}
  for _, x in ipairs(vars) do lams[#lams + 1] = "(" .. x.name .. " : " .. x.type .. ")" end
  local body = { "\nsection CentiLeanAttack\nset_option linter.all false\n" }
  for k, t in ipairs(inst) do
    local args = {}
    for j, x in ipairs(vars) do args[j] = value(x, t[j]) end
    body[#body + 1] = prefix .. ("#eval ((\"ci%d\", ((fun %s => decide %s) %s)) : String × Bool)\n")
      :format(k, table.concat(lams, " "), forall(parsed, rest), table.concat(args, " "))
  end
  local all_nat = true
  for _, x in ipairs(vars) do if x.kind ~= "nat" then all_nat = false end end
  local plaus = all_nat and not parsed.concl:find("∃", 1, true)
  if plaus then
    for seed = 1, 3 do
      body[#body + 1] = prefix .. ("set_option maxHeartbeats 100000 in\nexample : ∀ %s, %s := by\n  plausible (config := { randomSeed := some %d })\n")
        :format(table.concat(lams, " ") .. (#rest > 0 and (" " .. table.concat(rest, " ")) or ""), parsed.concl, seed)
    end
  end
  body[#body + 1] = "end CentiLeanAttack\n"
  return head .. table.concat(body) .. tail, plaus
end

-- Which instances computed, and which came out false; values `plausible` reported.
function M.read_search(out, vars)
  local computed, falses = {}, {}
  for k, b in out:gmatch('%("ci(%d+)", (%a+)%)') do
    computed[tonumber(k)] = true
    if b == "false" then falses[#falses + 1] = tonumber(k) end
  end
  local found = {}
  for block in (out .. "\n"):gmatch("Found a counter%-example!\n(.-)\n%-%-%-") do
    local t, ok = {}, true
    for j, x in ipairs(vars) do
      local val = block:match("\n" .. x.name:gsub("%p", "%%%0") .. " := ([%-%d]+)\n") or block:match("^" .. x.name:gsub("%p", "%%%0") .. " := ([%-%d]+)\n")
      if not val then ok = false; break end
      t[j] = val
    end
    if ok then found[#found + 1] = t end
  end
  return computed, falses, found
end

-- Phase 2: a refutation of the specialised instance, checked by Lean with the tactic list.
function M.confirm_file(head, parsed, vars, tuples, tail, prefix)
  prefix = prefix or ""
  local all = {}
  for _, b in ipairs(parsed.binders) do all[#all + 1] = b.raw end
  local body = { "\nsection CentiLeanAttack\nset_option linter.all false\n" }
  for k, t in ipairs(tuples) do
    local named = {}
    for j, x in ipairs(vars) do named[j] = "(" .. x.name .. " := (" .. t[j] .. " : " .. x.type .. "))" end
    body[#body + 1] = prefix .. ("set_option maxHeartbeats 200000 in\ntheorem centilean_refute_%d : ¬ %s := by\n  intro H\n  have := H %s\n  revert this\n  first\n  | decide; done\n  | norm_num; done\n  | simp; done\n  | omega; done\n  | grind; done\n  | aesop; done\n#print axioms centilean_refute_%d\n")
      :format(k, forall(parsed, all), table.concat(named, " "), k)
  end
  body[#body + 1] = "end CentiLeanAttack\n"
  return head .. table.concat(body) .. tail
end

-- Which refutations Lean accepted, with the three standard axioms at most.
function M.read_confirm(out, n)
  local ok = {}
  local has_error = out:find(": error", 1, true) ~= nil or out:match("^error:") ~= nil
  for k = 1, n do
    local nm = "centilean_refute_" .. k
    local ax = out:match("'[%w_.]*" .. nm .. "' depends on axioms: %[([^%]]*)%]")
    local clean = out:find("'[%w_.]*" .. nm .. "' does not depend on any axioms") ~= nil
    if ax then
      clean = true
      for x in ax:gmatch("[^,%s]+") do if x ~= "propext" and x ~= "Classical.choice" and x ~= "Quot.sound" then clean = false end end
    end
    ok[k] = clean and not has_error
  end
  return ok
end

local function range_of(vars, inst, computed)
  local parts, seen = {}, {}
  for j, x in ipairs(vars) do
    local vals, used = {}, {}
    for k, t in ipairs(inst) do if computed[k] and not used[t[j]] then used[t[j]] = true; vals[#vals + 1] = x.values[t[j]] end end
    parts[#parts + 1] = x.name .. "∈{" .. table.concat(vals, ",") .. "}"
    seen[j] = #vals
  end
  local c = 0
  for _ in pairs(computed) do c = c + 1 end
  return table.concat(parts, " ") .. " (" .. c .. " of " .. #inst .. " instances computed)"
end

-- Attack one lemma file. `lean(file_under_lean)` returns Lean's output or nil. Returns the record.
function M.attack(id, text, lean, limit)
  limit = limit or 24
  local head, st, tail, prefix = M.split_file(text)
  if not head then return { id = id, kind = "numeric", range = st, outcome = "not attacked" } end
  local parsed, why = M.parse_statement(st)
  if not parsed then return { id = id, kind = "numeric", range = why, outcome = "not computable" } end
  local vars, rest = M.variables(parsed)
  if #vars == 0 then return { id = id, kind = "numeric", range = "no variable over ℕ, ℤ, ℚ or Fin n", outcome = "not computable" } end
  local inst = M.instances(vars, limit)
  local file, plaus = M.search_file(head, parsed, vars, rest, inst, tail, prefix)
  local out = lean("search", file)
  if not out then return { id = id, kind = "numeric", range = "Lean did not run", outcome = "not attacked" } end
  local computed, falses, found = M.read_search(out, vars)
  local range = range_of(vars, inst, computed) .. (plaus and ", plausible seeds 1-3" or "")
  if next(computed) == nil and #found == 0 then return { id = id, kind = "numeric", range = range, outcome = "not computable" } end
  if #falses == 0 and #found == 0 then return { id = id, kind = plaus and "numeric+plausible" or "numeric", range = range, outcome = "survived" } end
  local tuples, labels = {}, {}
  for _, k in ipairs(falses) do
    if #tuples >= 3 then break end
    local t = {}
    for j, x in ipairs(vars) do t[j] = x.values[inst[k][j]] end
    tuples[#tuples + 1] = t
  end
  for _, t in ipairs(found) do if #tuples < 4 then tuples[#tuples + 1] = t end end
  for k, t in ipairs(tuples) do
    local s = {}
    for j, x in ipairs(vars) do s[j] = x.name .. "=" .. t[j] end
    labels[k] = table.concat(s, ",")
  end
  local out2 = lean("confirm", M.confirm_file(head, parsed, vars, tuples, tail, prefix)) or ""
  local ok = M.read_confirm(out2, #tuples)
  for k = 1, #tuples do
    if ok[k] then return { id = id, kind = "numeric+tactics", range = range .. "; refuted at " .. labels[k], outcome = "hit" } end
  end
  return { id = id, kind = "numeric", range = range .. "; candidate " .. table.concat(labels, " ") .. ", not confirmed", outcome = "suspect" }
end

-- For the swarm: point at a trial folder (SWARM_TRY), and keep an attack record.
function M.configure(o) DIR, TMP = o.dir or DIR, o.tmp or TMP end
function M.record(rec)
  local line = table.concat({ rec.id, rec.kind, (rec.range:gsub("[\t\n]", " ")), rec.outcome,
    os.date("!%Y-%m-%dT%H:%M:%SZ") }, "\t") .. "\n"
  local out, rc = run("mkdir -p " .. q(OWN) .. " && flock -o " .. q(OWN .. "/attacks.lock")
    .. " sh -ec " .. q("printf '%s' " .. q(line) .. " >> " .. q(OWN .. "/attacks.tsv")))
  assert(rc == 0, "could not record attack: " .. out)
end
-- Traverse viable plans from open roots. A goal already solved by any plan
-- no longer needs its other plans, even if its proof has yet to be assembled.
local function reachable(v, blocked)
  local live, seen, parents = {}, {}, {}
  local function visit(id)
    if seen[id] or (blocked and blocked[id]) then return end
    seen[id] = true
    local state = fact(v.facts, id)
    if state == "closed" or state == "refuted" then return end
    local goal = goal_of(v, id)
    if M.goalStatus(v.facts, goal) == "proved" then return end
    live[id] = true
    for _, plan in ipairs(goal.plans) do
      if M.planVal(v.facts, plan) == "unknown" then
        for _, part in ipairs(plan) do
          parents[part] = parents[part] or {}
          parents[part][id] = true
          visit(part)
        end
      end
    end
  end
  for _, root in ipairs(v.goals) do visit(root) end
  return live, parents
end

-- A suspect blocks every ancestor reached through viable plans. Walk the
-- remaining paths from the roots so shared work can still serve a clean root.
local function suspect_ancestors(v, live, parents)
  local blocked = {}
  local function mark(id)
    if blocked[id] then return end
    blocked[id] = true
    for parent in pairs(parents[id] or {}) do mark(parent) end
  end
  for id in pairs(live) do
    if fact(v.facts, id) == "suspect" then mark(id) end
  end
  return blocked
end

-- A live goal may still receive a direct attempt after its ranked gaps.
function M.ranks(v)
  local rank, held = {}, {}
  local live, parents = reachable(v)
  local blocked = suspect_ancestors(v, live, parents)
  local dispatchable = next(blocked) and reachable(v, blocked) or live
  for _, id in ipairs(v.reg) do
    local x = fact(v.facts, id)
    if x ~= "todo" then held[id] = x
    elseif not live[id] then held[id] = "not needed"
    elseif not dispatchable[id] then held[id] = "suspect plan"
    elseif (v.attempts[id] or 0) >= v.cap then held[id] = "at its cap"
    elseif v.budget and v.budget <= v.spent then held[id] = "budget spent" end
  end
  local pos = 0
  for _, it in ipairs(M.pick(v)) do
    if not held[it.id] then
      pos = pos + 1
      rank[it.id] = { pos = pos, key = it.key }
    end
  end
  return rank, held, live
end

local function lean_runner(id)
  local lean_run = dofile(path("scripts/lean_run.lua"))
  local slots = tonumber(os.getenv("LEAN_SLOTS") or "3")
  return function(phase, text)
    local file = OWN:gsub("^lean/", "") .. "/attack-" .. key_of(id):gsub("[^%w_.-]", "_") .. "-" .. phase .. ".lean"
    write("lean/" .. file, text)
    local out = lean_run.check(run, file, 60, "flock .lake/tmp-slot" .. math.random(slots))
    return out
  end
end

---------------------------------------------------------------------------------------------------------------
-- 5. Self-test: section 9 (Core section 15) and small cases; no Lean, no model
---------------------------------------------------------------------------------------------------------------
local function self_test()
  local fails = 0
  local function check(what, ok) print((ok and "ok: " or "FAIL: ") .. what); if not ok then fails = fails + 1 end end
  local function same(a, b)
    for k, x in pairs(b) do if a[k] ~= x then return false, k end end
    return true
  end
  local function mkRun(closed, plans, reg, att, spent, budget, cap)
    local f = {}
    for _, i in ipairs(closed) do f[i] = "closed" end
    return { facts = f, goal = { stmt = 0, plans = plans }, reg = reg, attempts = att, spent = spent, budget = budget, cap = cap }
  end
  local function row(s, st, closed, live, openLive, suspects, alive, refuted, blunders, failed, spent)
    return same(M.coreView(s), { status = st, closed = closed, live = live, openLive = openLive, suspects = suspects,
      plansAlive = alive, plansRefuted = refuted, blunders = blunders, failed = failed, spent = spent })
  end
  local reg5, reg13, reg10 = { 1, 2, 3, 4, 5 }, {}, {}
  for i = 1, 13 do reg13[i] = i end
  for i = 1, 10 do reg10[i] = i end
  local function att1084(upto) return { [3] = upto >= 1 and 2 or nil, [1] = upto >= 2 and 1 or nil } end
  -- Section 9: Erdős 1084, 889, 269, 835 (budget nil: none registered; Core writes 0).
  check("1084 statement: needs a plan", row(mkRun({}, {}, {}, {}, 0, nil, 12), "needsPlan", 0, 0, 0, 0, 0, 0, 0, 0, 0))
  check("1084 plan", row(mkRun({}, { reg5 }, reg5, {}, 55806, nil, 12), "working", 0, 0, 5, 0, 1, 0, 0, 0, 55806))
  check("1084 lemmas 3, 4", row(mkRun({ 3, 4 }, { reg5 }, reg5, att1084(1), 139273, nil, 12), "working", 2, 2, 3, 0, 1, 0, 0, 2, 139273))
  check("1084 lemmas 2, 5", row(mkRun({ 2, 3, 4, 5 }, { reg5 }, reg5, att1084(1), 221777, nil, 12), "working", 4, 4, 1, 0, 1, 0, 0, 2, 221777))
  check("1084 lemma 1: proved", row(mkRun(reg5, { reg5 }, reg5, att1084(2), 265403, nil, 12), "proved", 5, 5, 0, 0, 0, 0, 0, 3, 265403))
  check("889 in one span", row(mkRun(reg5, { reg5 }, reg5, {}, 58629, 2000000, 20), "proved", 5, 5, 0, 0, 0, 0, 0, 0, 58629))
  check("269 plan of 13", row(mkRun({}, { reg13 }, reg13, {}, 82460, 2000000, 20), "working", 0, 0, 13, 0, 1, 0, 0, 0, 82460))
  check("269 lemmas 5, 9", row(mkRun({ 5, 9 }, { reg13 }, reg13, {}, 169658, 2000000, 20), "working", 2, 2, 11, 0, 1, 0, 0, 0, 169658))
  check("835 plan of 10", row(mkRun({}, { reg10 }, reg10, {}, 107982, 2000000, 20), "working", 0, 0, 10, 0, 1, 0, 0, 0, 107982))
  check("835 lemma 7", row(mkRun({ 7 }, { reg10 }, reg10, {}, 154521, 2000000, 20), "working", 1, 1, 9, 0, 1, 0, 0, 0, 154521))
  do -- the counterfactual: lemma 1 of 1084 refuted at 08:45:26
    local s = mkRun({ 2, 3, 4, 5 }, { reg5 }, reg5, att1084(1), 221777, nil, 12); s.facts[1] = "refuted"
    local v = M.coreView(s)
    check("1084 counterfactual: needs a plan, closed 4, live 0, idle 4, 1 blunder, 1 refuted plan",
      v.status == "needsPlan" and v.closed == 4 and v.live == 0 and v.idle == 4 and v.blunders == 1 and v.plansRefuted == 1)
  end
  do -- section 11, the review's case repaired
    local f = { [1] = "refuted", [2] = "closed", [3] = "closed", [4] = "closed", [5] = "closed" }
    local reg = { 1, 2, 3, 4, 5, 6 }
    local s = { facts = f, goal = { stmt = 0, plans = { { 1, 2, 3, 4, 5 } } }, reg = reg, attempts = {}, spent = 0, cap = 3 }
    local a = M.coreView(s)
    local s2 = { facts = f, goal = { stmt = 0, plans = { { 6, 2, 3, 4, 5 }, { 1, 2, 3, 4, 5 } } }, reg = reg, attempts = {}, spent = 0, cap = 3 }
    local b = M.coreView(s2)
    check("repaired: needs a plan with 4/0/4, then working with 4/4/0, 1 blunder, 1 refuted, 1 alive",
      a.status == "needsPlan" and a.closed == 4 and a.live == 0 and a.idle == 4 and b.status == "working"
      and b.closed == 4 and b.live == 4 and b.idle == 0 and b.blunders == 1 and b.plansRefuted == 1 and b.plansAlive == 1)
  end
  -- Section 12: ra and rb; history is told apart; a failure is visible.
  local function ra() return { facts = { [2] = "closed", [3] = "closed" }, goal = { stmt = 0, plans = { { 1, 2, 3 } } }, reg = { 1, 2, 3 }, attempts = {}, spent = 30, budget = 100, cap = 3 } end
  local rb = { facts = { [2] = "closed", [3] = "closed", [4] = "refuted", [5] = "refuted", [6] = "refuted" },
    goal = { stmt = 0, plans = { { 1, 2, 3 }, { 4 }, { 5 }, { 6 } } }, reg = { 1, 2, 3, 4, 5, 6 }, attempts = {}, spent = 90, budget = 100, cap = 3 }
  do
    local a, b = M.coreView(ra()), M.coreView(rb)
    check("ra and rb: same status, closed, live, open; 3 blunders, 3 refuted plans, spent 30 and 90",
      a.status == b.status and a.closed == b.closed and a.live == b.live and a.openLive == b.openLive
      and b.blunders == 3 and b.plansRefuted == 3 and a.spent == 30 and b.spent == 90)
    local r = ra(); r.attempts[1] = 1
    check("a failed attempt is visible", M.coreView(r).failed == 1)
  end
  do -- section 13: the seven answers
    local one = function() return 1 end
    local capped = ra(); capped.attempts = { [1] = 3, [2] = 3, [3] = 3 }
    local spent = ra(); spent.spent = 100
    local sus = ra(); sus.facts[1] = "suspect"
    local ref = ra(); ref.facts[1] = "refuted"
    local clo = ra(); clo.facts[1] = "closed"
    local st = ra(); st.facts[0] = "refuted"
    local a = M.adviseCore
    check("advise: work 1, replan, budget spent, settle 1, write a plan, hand to checker, statement suspect",
      a(one, ra()).what == "work" and a(one, ra()).id == 1 and a(one, capped).what == "replan"
      and a(one, spent).what == "budgetSpent" and a(one, sus).what == "settle" and a(one, sus).id == 1
      and a(one, ref).what == "writePlan" and a(one, clo).what == "handToChecker" and a(one, st).what == "statementSuspect")
    ref.spent = ref.budget
    check("exhausted budget stops a run with all plans refuted", a(one, ref).what == "budgetSpent")
    local nob = ra(); nob.budget = nil; nob.spent = 10 ^ 9
    check("no registered budget never says budget spent", a(one, nob).what == "work")
  end
  do -- fairness: the review's starve, repaired, and the bound on random cases
    local est = function(i) return i == 1 and 1 or 2 end
    local ids = { 1, 2, 3 }
    local function failN(est_, ids_, n_, att)
      att = { table.unpack(att or {}) }
      local t = {}
      for k, x in pairs(att) do t[k] = x end
      for _ = 1, n_ do local i = M.pickCore(est_, t, ids_); if i then t[i] = (t[i] or 0) + 1 end end
      return t
    end
    check("starve: lemma 1, again lemma 1, then lemma 2",
      M.pickCore(est, {}, ids) == 1 and M.pickCore(est, failN(est, ids, 1), ids) == 1 and M.pickCore(est, failN(est, ids, 2), ids) == 2)
    check("a tie goes to the first", M.pickCore(function() return 0 end, {}, { 7, 3, 5 }) == 7)
    math.randomseed(7)
    local ok = true
    for _ = 1, 300 do
      local m = math.random(1, 5)
      local l, e = {}, {}
      for i = 1, m do l[i] = i; e[i] = math.random(0, 6) end
      local estf = function(i) return e[i] end
      local j = math.random(1, m)
      local bound = m * (e[j] + 1)
      local att, steps = {}, 0
      while M.pickCore(estf, att, l) ~= j do
        local i = M.pickCore(estf, att, l); att[i] = (att[i] or 0) + 1; steps = steps + 1
        if steps > bound then ok = false; break end
      end
    end
    check("fair_bound: a candidate is picked after at most (candidates) x (its key + 1) failures elsewhere (300 random cases)", ok)
  end
  do -- the swarm adapter, on a snapshot built by hand
    local snap = { goals = { "A/One", "A/Two", "A/Three", "A/Four" }, paths = {}, cap = 5, budget = nil,
      sketches = { { id = "A__Two.s1", parent = "A/Two", gaps = { "sub/A__Two.s1.1", "sub/A__Two.s1.2" } },
        { id = "A__Four.s1", parent = "A/Four", gaps = { "sub/A__Four.s1.1" }, dropped = true } },
      solved = { ["A/One"] = true, ["sub/A__Two.s1.1"] = true },
      records = { { lemma = "A/Three", worker = "w1", result = "failed", tokens = 10 },
        { lemma = "A/Three", worker = "w2", result = "failed", tokens = 5 },
        { lemma = "A/Two", worker = "w1", result = "sketched", tokens = 7 },
        { lemma = "A/Two", worker = "w1", result = "dropped", tokens = 13 },
        { lemma = "A/Two", worker = "assembler", result = "failed", tokens = 21 },
        { lemma = "A/One", worker = "w1", result = "proved", tokens = 3 } },
      attacks = {} }
    local v = M.view(snap)
    local r = M.recorded(v)
    check("view: 1 proved, 1 working, 2 need a plan; closed 2; 4 open; 1 proved and 1 open plan, 1 dropped; 2 failed, 18 budget tokens",
      r.proved == 1 and r.working == 1 and r.needsPlan == 2 and r.closed == 2 and r.open == 4 and r.plansProved == 1
      and r.plansAlive == 1 and r.plansDropped == 1 and r.failed == 2 and r.spent == 18 and v.by_worker["A/Three"].w2 == 1)
    check("advise: checker, the open gap, write a plan, write a plan",
      M.advise(v, "A/One").what == "handToChecker" and M.advise(v, "A/Two").id == "sub/A__Two.s1.2"
      and M.advise(v, "A/Three").what == "writePlan" and M.advise(v, "A/Four").what == "writePlan")
    local order = M.pick(v)
    check("pick: gap (1 + 0), Four (1 + 0), Three (1 + 2)", #order == 3 and order[1].id == "sub/A__Two.s1.2"
      and order[2].id == "A/Four" and order[3].id == "A/Three" and order[3].key == 3)
    snap.records[#snap.records + 1] = { lemma = "sub/unknown.1", worker = "w1", result = "failed", tokens = 11 }
    snap.records[#snap.records + 1] = { lemma = "sub/A__Four.s1.1", worker = "w2", result = "failed", tokens = 2 }
    local with_orphan = M.view(snap)
    check("view: an unknown gap counts as an orphan, a dropped plan's gap stays known",
      with_orphan.orphan_attempts == 1 and with_orphan.spent == 31
      and not with_orphan.attempts["sub/unknown.1"] and with_orphan.attempts["sub/A__Four.s1.1"] == 1)
    snap.records[#snap.records] = nil
    snap.records[#snap.records] = nil
    snap.attacks = { ["sub/A__Two.s1.2"] = { outcome = "hit" } }
    local v2 = M.view(snap)
    local r2 = M.recorded(v2)
    check("a refuted gap ends its plan, not the goal: write a plan; 1 refuted plan, 1 refuted lemma; the closed gap is idle",
      M.advise(v2, "A/Two").what == "writePlan" and r2.plansRefuted == 1 and r2.blunders == 1 and r2.idle == 1 and r2.closed == 2)
    snap.attacks = { ["sub/A__Two.s1.2"] = { outcome = "suspect" } }
    local v3 = M.view(snap)
    check("a suspect is settled first and gets no prover; status unchanged",
      M.advise(v3, "A/Two").what == "settle" and M.goalStatus(v3.facts, { stmt = "A/Two", plans = v3.plans["A/Two"] }) == "working"
      and #M.pick(v3) == 2)
    snap.attacks = { ["A/Three"] = { outcome = "hit" } }
    check("a refuted goal statement: statement suspect", M.advise(M.view(snap), "A/Three").what == "statementSuspect")
    snap.attacks, snap.budget = {}, 18
    do
      snap.budget = nil
      local rank, held = M.ranks(M.view(snap))
      snap.budget = 18
      check("ranks: the open gap first, the closed goal held, the gap of the dropped outline held",
        rank["sub/A__Two.s1.2"].pos == 1 and held["A/One"] == "closed" and held["sub/A__Four.s1.1"] and not held["A/Two"])
    end
    check("budget spent: stop, and pick offers nothing", M.advise(M.view(snap), "A/Two").what == "budgetSpent" and #M.pick(M.view(snap)) == 0)
    snap.budget = nil
    snap.records[#snap.records + 1] = { lemma = "sub/A__Two.s1.2", worker = "w1", result = "failed", tokens = 0 }
    for _ = 1, 4 do snap.records[#snap.records + 1] = { lemma = "sub/A__Two.s1.2", worker = "w1", result = "failed", tokens = 0 } end
    check("a gap at its cap: replan", M.advise(M.view(snap), "A/Two").what == "replan")
    check("attacks: the strongest outcome is kept",
      M.read_attacks("x\tnumeric\tr\tsurvived\nx\tnumeric\tr\thit\nx\tnumeric\tr\tsuspect\n").x.outcome == "hit")
  end
  do -- G = (A and B) or C; H = A and D
    local snap = {
      goals = { "G", "H" }, solved = {}, records = {},
      sketches = {
        { parent = "G", gaps = { "A", "B" } },
        { parent = "G", gaps = { "C" } },
        { parent = "H", gaps = { "A", "D" } },
      },
    }
    local _, held = M.ranks(M.view(snap))
    check("reachability: both roots and all their parts are live", next(held) == nil)
    local rank
    snap.solved.C = true
    rank, held = M.ranks(M.view(snap))
    check("reachability: closing C holds G and B, while H still needs A and D",
      held.G == "not needed" and held.B == "not needed" and not rank.B
      and rank.A and rank.D and not held.H)
    snap.solved.H = true
    rank, held = M.ranks(M.view(snap))
    check("reachability: closing H holds every remaining part",
      held.A == "not needed" and held.B == "not needed" and held.D == "not needed" and next(rank) == nil)
  end
  do -- A suspect holds its siblings, including through a nested plan.
    local snap = {
      goals = { "G", "H" }, solved = {}, records = {},
      attacks = { A = { outcome = "suspect" } },
      sketches = {
        { parent = "G", gaps = { "A", "B" } },
        { parent = "H", gaps = { "B", "D" } },
      },
    }
    local rank, held = M.ranks(M.view(snap))
    check("suspect isolation: shared B still serves clean root H",
      held.A == "suspect" and held.G == "suspect plan" and rank.B and not held.B)
    snap.goals = { "G" }
    rank, held = M.ranks(M.view(snap))
    check("suspect isolation: A holds its sibling B", held.B == "suspect plan" and not rank.B)

    snap.attacks = { X = { outcome = "suspect" } }
    snap.sketches[2] = { parent = "A", gaps = { "X", "Y" } }
    rank, held = M.ranks(M.view(snap))
    check("suspect isolation: nested X holds B and Y",
      held.X == "suspect" and held.B == "suspect plan" and held.Y == "suspect plan"
      and not rank.B and not rank.Y)
    snap.attacks.Y = { outcome = "hit" }
    rank, held = M.ranks(M.view(snap))
    check("suspect isolation: refuted sub-plan does not hold the outer plan",
      rank.B and not held.B and held.X == "suspect")
  end
  do -- the adversary, offline
    local p = assert(M.parse_statement("theorem foo_s1_1 (n m : ℕ) {k : ℤ} (P : Set ℕ) [inst : Fact (1 < 2)] (i : Fin 3) (h : 1 ≤ n)\n  (h2 : ∀ x : ℕ, x ≤ n) :\n  n * n ≤ 2 * n + m "))
    local vars, rest = M.variables(p)
    check("binders: n, m, k, i are variables; P, inst, h, h2 stay", #p.binders == 7 and #vars == 4 and vars[3].name == "k"
      and vars[4].kind == "fin" and #vars[4].values == 3 and #rest == 4 and p.concl == "n * n ≤ 2 * n + m")
    local inst = M.instances({ vars[1], vars[2] }, 6)
    check("instances: smallest sum first", #inst == 6 and inst[1][1] == 1 and inst[1][2] == 1 and inst[2][1] + inst[2][2] == 3)
    check("a binder named by Lean (x✝) is not a variable", #M.variables(assert(M.parse_statement("theorem t (x✝ : ℕ) : x✝ = x✝"))) == 0)
    local head, st, tail = M.split_file("import Mathlib\n\nnamespace X\n\n/-- doc -/\ntheorem t (n : ℕ) : n = n := by\n  sorry\n\nend X\n")
    check("a file splits at its open lemma, docstring left out", head == "import Mathlib\n\nnamespace X\n\n" and st == "theorem t (n : ℕ) : n = n " and tail == "\nend X\n")
    local h2, _, _, pre = M.split_file("import Mathlib\n/-- a -/\ntheorem s : True := trivial\nopen scoped Classical in\n/-- b -/\ntheorem t (n : ℕ) : n = n := by\n  sorry\n")
    check("`open ... in` before the lemma goes before each attack command", pre == "open scoped Classical in\n" and h2 == "import Mathlib\n/-- a -/\ntheorem s : True := trivial\n")
    local c, f, found = M.read_search('("ci1", true)\n("ci2", false)\nx.lean:3:1: error: \n===================\nFound a counter-example!\nn := 3\nm := 0\nguard: 1 ≤ 3\n-------------------\n', { { name = "n" }, { name = "m" } })
    check("search output: computed, false, plausible's values", c[1] and c[2] and f[1] == 2 and found[1][1] == "3" and found[1][2] == "0")
    local ok = M.read_confirm("'X.centilean_refute_1' depends on axioms: [propext, sorryAx]\n'X.centilean_refute_2' depends on axioms: [Quot.sound]\n", 3)
    check("only a refutation with the standard axioms counts", not ok[1] and ok[2] and not ok[3])
    local failed = M.read_confirm("x.lean:3:1: error: unsolved goals\n'X.centilean_refute_1' does not depend on any axioms\n", 1)
    check("a confirmation run with a Lean error cannot report a refutation", not failed[1])
    -- A whole attack with a fake Lean: the first instance is false and Lean confirms it.
    local calls = {}
    local fake = function(phase, text)
      calls[#calls + 1] = phase
      if phase == "search" then return '("ci1", false)\n("ci2", true)\n' end
      return text:find("(n := (0 : ℕ))", 1, true) and "'centilean_refute_1' depends on axioms: [propext]\n" or ""
    end
    local rec = M.attack("x", "import Mathlib\ntheorem t (n : ℕ) : 0 < n := by\n  sorry\n", fake, 4)
    check("attack: a confirmed refutation is a hit", rec.outcome == "hit" and calls[1] == "search" and calls[2] == "confirm")
    local rec2 = M.attack("x", "import Mathlib\ntheorem t (n : ℕ) : 0 < n := by\n  sorry\n", function(phase) return phase == "search" and '("ci1", false)\n' or "" end, 4)
    check("attack: an unconfirmed candidate is a suspect", rec2.outcome == "suspect")
    local rec3 = M.attack("x", "import Mathlib\ntheorem t (P : Set ℕ) : P = P := by\n  sorry\n", fake, 4)
    check("attack: no numeric variable cannot be searched, and Lean is not asked", rec3.outcome == "not computable" and #calls == 2)
    local rec4 = M.attack("x", "import Mathlib\ntheorem t (n : ℕ) : n = n := by\n  sorry\n", function() return "" end, 4)
    check("attack: nothing computed cannot be searched", rec4.outcome == "not computable")
  end
  if fails > 0 then print(fails .. " failed"); os.exit(1) end
  print("All CentiLEAN checks passed.")
end

---------------------------------------------------------------------------------------------------------------
-- 6. Command line
---------------------------------------------------------------------------------------------------------------
local function options()
  local o, rest = {}, {}
  local i = 2
  while arg[i] do
    if arg[i] == "--budget" then o.budget = tonumber(arg[i + 1]); i = i + 2
    elseif arg[i] == "--cap" then o.cap = tonumber(arg[i + 1]); i = i + 2
    elseif arg[i] == "--all" then o.all = true; i = i + 1
    else rest[#rest + 1] = arg[i]; i = i + 1 end
  end
  o.budget = o.budget or tonumber(os.getenv("CENTILEAN_BUDGET") or "")
  o.cap = o.cap or tonumber(os.getenv("CENTILEAN_CAP") or "")
  return o, rest
end

local commands = {}
function commands.view() local o = options(); M.print_recorded(M.view(M.snapshot(o))) end
function commands.advise() local o = options(); local v = M.view(M.snapshot(o)); M.print_recorded(v); print(); M.print_advice(v) end
function commands.attack()
  local o, files = options()
  run("mkdir -p " .. q(OWN))
  local snap = M.snapshot(o)
  local v = M.view(snap)
  local todo = {}
  if #files > 0 then
    for _, f in ipairs(files) do todo[#todo + 1] = { id = name_of(f), path = f } end
  else
    -- Gaps of outlines first: those are the lemmas the attack is for. With --all, open goals as well.
    for _, sk in ipairs(snap.sketches) do
      if not sk.dropped or o.all then for _, g in ipairs(sk.gaps) do todo[#todo + 1] = { id = g, path = snap.paths[g] } end end
    end
    if o.all then for _, g in ipairs(snap.goals) do todo[#todo + 1] = { id = g, path = snap.paths[g] } end end
  end
  for _, t in ipairs(todo) do
    local text = read(t.path)
    if not text then print(t.id, "no such file")
    elseif v.facts[t.id] == "closed" and not o.all then print(t.id, "closed, not attacked")
    else
      local rec = M.attack(t.id, text, lean_runner(t.id))
      print(("%-44s %-16s %s"):format(t.id, rec.outcome, rec.range))
      M.record(rec)
    end
  end
end
commands["self-test"] = self_test

if arg and arg[0] and arg[0]:match("centilean%.lua$") then
  local c = commands[arg[1] or "view"]
  if not c then io.stderr:write("usage: centilean.lua view | advise | attack [--all] [file ...] | self-test\n"); os.exit(2) end
  c()
end
return M
