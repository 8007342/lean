#!/usr/bin/env lua
-- A small fleet of local models working on the same open lemmas, with Lean as the only judge.
--
--   lua scripts/swarm.lua start  [minutes]   start every worker in fleet.json, commit what Lean accepts
--   lua scripts/swarm.lua worker <name> <minutes> <commit>   one worker (started by `start`)
--   lua scripts/swarm.lua report             counts per worker and per lemma
--   lua scripts/swarm.lua self-test          checks that need no model and no Lean
--
-- How they work together:
--   * Quick workers try every lemma first. Slow workers prefer lemmas that quick ones failed on.
--   * A failed proof and Lean's error go on a shared board. Workers with `reads_notes` see them.
--   * As soon as Lean accepts a proof, every other worker drops that lemma, even in mid-answer.
-- A model never writes the statement, and cannot mark anything as proved. Nothing leaves this
-- computer except requests to the Tillandsias inference service. The journal holds counts only.
local ROOT = arg[0]:match("^(.*)/scripts/[^/]+$") or "."
if not ROOT:match("^/") then local p = io.popen("cd '" .. ROOT .. "' && pwd"); ROOT = p:read("l"); p:close() end
-- SWARM_TRY=<folder under lean/.lake> runs a trial there: its own fleet.json and lemmas.txt, nothing committed.
local TRIAL = os.getenv("SWARM_TRY")
assert(not TRIAL or TRIAL:match("^tmp%-[%w%-]+$"), "a trial folder is called tmp-<name>")
local DIR = TRIAL and ("lean/.lake/" .. TRIAL) or "lean/journal/swarm-1"
local TMP = TRIAL and DIR or "lean/.lake/tmp-swarm"
local LEAN_SLOTS = tonumber(os.getenv("LEAN_SLOTS") or "3")
io.stdout:setvbuf("line")

local function q(s) return "'" .. tostring(s):gsub("'", "'\\''") .. "'" end
local function run(cmd)
  local p = io.popen("cd " .. q(ROOT) .. " && { " .. cmd .. "\n}; echo \"rc=$?\""); local s = p:read("a"); p:close()
  local body, rc = s:match("^(.*)rc=(%d+)%s*$")
  return body or s, tonumber(rc) or 1
end
local function path(p) return ROOT .. "/" .. p end
local function write(p, s) local f = assert(io.open(path(p), "w")); f:write(s); f:close() end
local function read(p) local f = io.open(path(p)); if not f then return nil end; local s = f:read("a"); f:close(); return s end
local function exists(p) local f = io.open(path(p)); if f then f:close() end; return f ~= nil end
local function field(json_file, filter) return (run("jq -j " .. q(filter) .. " " .. q(json_file)):gsub("%s+$", "")) end

local prompts = dofile(path("scripts/prompts.lua"))
local sketch = dofile(path("scripts/sketch.lua"))
-- CentiLEAN (scripts/centilean.lua): the order of work, and a refuter that runs before any model is paid.
local centilean = dofile(path("scripts/centilean.lua"))
centilean.configure({ dir = DIR, tmp = TMP })
-- The rules for reading a proof out of a reply are the ones the comparison uses.
local source = assert(read("scripts/local_prover.lua"))
local proof_of = assert(load(assert(source:match("\n(local FORBIDDEN.-)\nfor sample = ")) .. "\nreturn proof_of"))()
-- Commands that run code while Lean checks the file, or weaken the check, are refused here as well.
local ALSO_FORBIDDEN = { "run_tac", "run_cmd", "run_elab", "by_elab", "elab", "macro", "initialize", "set_option",
  "ofReduceBool", "skipKernelTC", "unsafeCast", "unsafeIO" }
local function refused(code)
  local command = ("\n" .. code):match("\n%s*(#%a+)")
  if command then return command end
  for _, w in ipairs(ALSO_FORBIDDEN) do if code:find("%f[%w_]" .. w .. "%f[^%w_]") then return w end end
end

local function parse_lemmas(list)
  local lemmas = {}
  for line in (list or ""):gmatch("[^\n]+") do
    if not line:match("^#") then lemmas[#lemmas + 1] = line end
  end
  return lemmas
end
local lemmas = parse_lemmas(read(DIR .. "/lemmas.txt"))
local function name_of(p) return p:match("([^/]+/[^/]+)%.lean$") end
local function key(p) return (name_of(p):gsub("/", "__")) end
local function solved(p) return exists(TMP .. "/solved/" .. key(p) .. ".lean") end

-- Attempts so far: by this worker and by all. Read from the journal, so a restart goes on where it stopped.
local function count_history(journal, me)
  local mine, all = {}, {}
  for line in (journal or ""):gmatch("[^\n]+") do
    local l, w = line:match('"lemma":"([^"]+)","worker":"([^"]+)"')
    local result = line:match('"result":"([^"]+)"')
    if l and w ~= "assembler" and result ~= "dropped" and result ~= "sketched" then
      all[l] = (all[l] or 0) + 1
      if w == me then mine[l] = (mine[l] or 0) + 1 end
    end
  end
  return mine, all
end

-- What to try next. Fewest own tries first; a slow worker (`after` > 0) prefers lemmas that others have
-- already failed on.
local function better(a, b)
  for i = 1, #a do if a[i] ~= b[i] then return a[i] < b[i] end end
  return false
end
local function current()
  local list = {}
  for l in (read(TMP .. "/subs.txt") or ""):gmatch("[^\n]+") do list[#list + 1] = l end
  for _, l in ipairs(lemmas) do list[#list + 1] = l end
  return list
end
local function lemma_text(p, commit)
  if p:match("^lean/%.lake/") then return read(p), 0 end
  return run("git show " .. q(commit .. ":" .. p))
end
-- A lemma that imports another proof file can pass the axiom check only once that file is proved and compiled again:
-- until then Lean sees its `sorry`. Such a lemma waits.
local function ready(p, given)
  if not given and p:match("^lean/%.lake/") then return true end
  local text = given or read(p) or ""
  for m in text:gmatch("\nimport (LeanBoard%.Proofs%.[%w_.]+)") do
    local rel = m:gsub("%.", "/")
    local src, olean = "lean/" .. rel .. ".lean", "lean/.lake/build/lib/lean/" .. rel .. ".olean"
    if (read(src) or "sorry"):find("%f[%w_]sorry%f[^%w_]") then return false end
    local _, newer = run("test " .. q(olean) .. " -nt " .. q(src))
    if newer ~= 0 then return false end
  end
  return true
end

local function ranks()
  return centilean.ranks(centilean.view(centilean.snapshot()))
end

local function needed(p, held, live)
  if not held then
    local _, current_held, current_live = ranks()
    held, live = current_held, current_live
  end
  local name = name_of(p)
  return live[name] and not held[name] and not solved(p)
end

local function choose(me, w, busy)
  local mine, all = count_history(read(DIR .. "/attempts.jsonl"), me)
  -- CentiLEAN: `order[n].pos` is the lemma's place in `pick` (least estimate + failed attempts, by all workers).
  -- `held[n]`: no prover now (refuted, suspect, only in a refuted or dropped outline, or at the cap of 20).
  local order, held, live = ranks()
  local best, rank, later
  for i, p in ipairs(current()) do
    local n = name_of(p)
    if busy[p] or not needed(p, held, live) then goto skip end
    local m, others = mine[n] or 0, (all[n] or 0) - (mine[n] or 0)
    -- A replay worker hands in answers written beforehand (for example outlines by a planner), one file per try.
    if w.style == "replay" and not read(TMP .. "/replay/" .. me) and not read(TMP .. "/replay/" .. me .. "/" .. key(p) .. "." .. (m + 1) .. ".txt") then goto skip end
    if m < w.attempts and ready(p) then
      -- `strict`: two workers share one model, so the slow one leaves it to the quick one until enough tries failed.
      if w.strict and others < w.after then later = p; goto skip end
      local r = { others < w.after and 1 or 0, order[n] and order[n].pos or math.huge, m, i }
      if not rank or better(r, rank) then best, rank = p, r end
    end
    ::skip::
  end
  if not best and later then return later, "later" end
  return best, best and (mine[name_of(best)] or 0) + 1
end

-- Runs Lean on a file, at most LEAN_SLOTS at a time. Only a check that really took place counts (see lean_run.lua).
local lean_run = dofile(path("scripts/lean_run.lua"))
local slow = 0
local function run_lean(file)
  local info = {}
  local out, rc = lean_run.check(run, file, 240, "flock .lake/tmp-slot" .. math.random(LEAN_SLOTS), info)
  if not out then print("Lean cannot check anything right now, stopping; this attempt is not recorded"); os.exit(4) end
  if info.slow then slow = slow + 1 end
  return out, rc
end

local function lean(me, text, decl_full)
  local file = TMP:gsub("^lean/", "") .. "/check/" .. me .. ".lean"
  write("lean/" .. file, text .. "\n#print axioms " .. decl_full .. "\n")
  local out = run_lean(file)
  out = out:gsub("%.lake/tmp%-[%w%-]+/check/", "")
  local clean = out:find("does not depend on any axioms", 1, true) ~= nil
  local ax = out:match("depends on axioms: %[([^%]]*)%]")
  if ax then
    clean = true
    for x in ax:gmatch("[^,%s]+") do if x ~= "propext" and x ~= "Classical.choice" and x ~= "Quot.sound" then clean = false end end
  end
  return clean and not out:find(": error", 1, true), out
end

-- Where a worker may send requests: this computer's inference service, or the forge's own router, which is the
-- only way to models on other hosts. Never another host directly.
local function allowed(url) return url:match("^http://inference:%d+/") ~= nil or url == "http://localhost:13306/v1" end
-- Asking for a model that is not loaded makes the server load it and perhaps drop another one. So look first.
-- The router decides for itself, so it is not asked.
local function loaded(w)
  if not w.url:match("^http://inference:") then return true end
  local names = run("curl -sS -m 20 " .. q(w.url .. "/health") .. " | jq -r '.all_models_loaded[]|select(.status==\"ready\" or .status==\"in_use\")|.model_name'")
  return ("\n" .. names):find("\n" .. w.model .. "\n", 1, true) ~= nil
end
-- "No room right now" (503 with Retry-After) is not a failure: the seconds to wait, or nil.
local function busy(headers)
  local status = headers:match("^HTTP/%S+ (%d+)")
  if status ~= "503" and status ~= "429" then return nil end
  local wait = tonumber(headers:lower():match("\nretry%-after:%s*(%d+)"))
  return wait and math.max(5, math.min(wait, 600))
end

-- A streamed answer, put together. An answer without a finish reason was broken off on the way.
local function join_stream(file)
  return (run("sed -n 's/^data: *//p' " .. q(file) .. " | grep -v '^\\[DONE\\]' | jq -cs '{text: (map(.choices[0]?.delta.content // \"\")|add // \"\"), "
    .. "finish: (map(.choices[0]?.finish_reason // empty)|last // \"\"), tokens: (map(.usage.completion_tokens? // empty)|last // 0)}' 2>/dev/null"))
end

-- Poll the same scheduler gate while curl is running. Closing curl frees the model.
local function model_request(p, cmd)
  if not needed(p) then return false, 77 end
  local gate = "lua " .. q(path("scripts/swarm.lua")) .. " needed " .. q(p)
  local _, rc = run("( " .. cmd .. " & pid=$!\n"
    .. "while kill -0 $pid 2>/dev/null; do if ! " .. gate
    .. "; then kill $pid 2>/dev/null; wait $pid 2>/dev/null; exit 77; fi; sleep 1; done; wait $pid )")
  return rc ~= 77 and needed(p), rc
end

-- Returns text, tokens, reason. A held goal drops any reply already in flight.
local function ask(me, w, messages, p)
  local t = TMP .. "/chat/" .. me
  write(t .. ".msgs", messages)
  run("jq -n --arg m " .. q(w.model) .. " --slurpfile x " .. q(t .. ".msgs") .. " --argjson e " .. q(w.extra)
    .. " '{model:$m, messages:$x[0], temperature:" .. w.temperature .. ", max_tokens:" .. w.max_tokens .. ", stream:true, stream_options:{include_usage:true}} + $e' > " .. q(t .. ".req"))
  local live, rc = model_request(p, "curl -sSN -D " .. q(t .. ".headers") .. " -m " .. w.timeout .. " " .. q(w.url .. "/chat/completions") .. " -H 'content-type: application/json' -d @" .. q(t .. ".req")
    .. " > " .. q(t .. ".reply") .. " 2> " .. q(t .. ".err"))
  if not live then return nil, 0, "dropped" end
  write(t .. ".answer", join_stream(t .. ".reply"))
  local reason = run("jq -j .finish " .. q(t .. ".answer"))
  if rc ~= 0 or reason == "" then return nil, 0, "service", busy(read(t .. ".headers") or "") end
  return (run("jq -j .text " .. q(t .. ".answer"))), tonumber((run("jq -j .tokens " .. q(t .. ".answer")))) or 0, reason
end
local function add(me, messages, role, text)
  local t = TMP .. "/chat/" .. me
  write(t .. ".txt", text); write(t .. ".add", messages)
  return (run("jq -c --arg r " .. role .. " --rawfile t " .. q(t .. ".txt") .. " '. + [{role:$r, content:$t}]' " .. q(t .. ".add")))
end

local FINDER = os.getenv("LEMMA_FINDER") or ""
local function experts(question)
  if FINDER == "" or not question then return "" end
  local out, rc = run("timeout 120 " .. FINDER .. " search " .. q(question:gsub("%s+", " "):sub(1, 600)) .. " -k 8 2>/dev/null")
  if rc ~= 0 or out:find("^unsupported") or out:find("^not%-ready") or out:match("^%s*$") then return "" end
  return "\n\nMathlib lemmas that may help (Lean confirms that they exist):\n" .. out:sub(1, 3000)
end
local function question_after(err)
  local name = err:match("[Uu]nknown [%a ]*`([^`]+)`") or err:match("[Uu]nknown [%a ]*\x27([^\x27]+)\x27")
  if name then return (name:gsub("[%._]", " ")) end
  return err:match("⊢ ([^\n]+)")
end

local SYSTEM = "You are an expert in Lean 4 and Mathlib. You are given a Lean file with one theorem whose proof is `sorry`. "
  .. "Reply with one ```lean code block that holds the whole proof of that theorem, starting at the word `theorem`. "
  .. "You may put helper lemmas before it, each fully proved. Keep the statement exactly as it is. "
  .. "Do not use axioms or native_decide. Use current Lean 4 Mathlib names. If one step is too hard, you may write "
  .. "`sorry` for that step only, at most six times: Lean checks the rest, and each gap becomes a lemma of its own."

-- Proofs worth trying before any model is asked. No tokens, only Lean.
local AUTOMATIC = { "  decide +kernel", "  intros\n  simp_all", "  intros\n  grind", "  intros\n  omega", "  intros\n  aesop",
  "  revert ρ\n  decide +kernel", "  intros\n  positivity", "  intros\n  nlinarith" }

-- Keeps the first accepted proof of a lemma; the other workers see the file and drop the lemma.
local function accept(me, p, whole)
  if not needed(p) then return "dropped" end
  write(TMP .. "/solved/" .. me .. ".part", whole)
  assert(os.rename(path(TMP .. "/solved/" .. me .. ".part"), path(TMP .. "/solved/" .. key(p) .. ".lean")))
  return "proved"
end

-- One step at a time, for models trained to answer a proof state with a single tactic (BFS-Prover).
-- Lean tries many candidates in one go: each is a copy of the theorem with its own name. A copy without
-- errors is a proof; a copy whose only error is "unsolved goals" is a position to go on from.
local function copies(head, statement, decl, bodies)
  local text, ranges = head, {}
  for k, body in ipairs(bodies) do
    local _, before = text:gsub("\n", "")
    text = text .. statement:gsub("theorem " .. decl:gsub("%p", "%%%0"), function() return "theorem " .. decl .. "_try" .. k end, 1)
      .. ":= by\n" .. body .. "\n\n"
    local _, after = text:gsub("\n", "")
    ranges[k] = { before + 1, after }
  end
  return text, ranges
end
local function verdicts(out, file, ranges)
  local v = {}
  for k in ipairs(ranges) do v[k] = { errors = 0 } end
  local marks = {}
  for at, line, kind, start in ("\n" .. out .. "\n"):gmatch("()\n" .. file:gsub("%p", "%%%0") .. ":(%d+):%d+: (%a+)[^:\n]*: ()") do
    marks[#marks + 1] = { at = at, line = tonumber(line), kind = kind, start = start }
  end
  for i, m in ipairs(marks) do
    if m.kind == "error" then
      local text = ("\n" .. out .. "\n"):sub(m.start, (marks[i + 1] and marks[i + 1].at or #out + 3) - 1)
      for k, r in ipairs(ranges) do
        if m.line >= r[1] and m.line <= r[2] then v[k].errors = v[k].errors + 1; v[k].state = text:match("^unsolved goals\n(.-)%s*$") end
      end
    end
  end
  return v
end
local STEP_TRIES = 8
local function steps(me, w, p, file, a, b, decl, ns, stop)
  local start = file:sub(1, a):find("\ntheorem [^\n]*" .. decl:gsub("%p", "%%%0")) + 1
  local head, statement = file:sub(1, start - 1), file:sub(start, a - 1)
  local doc = head:match("()/%-%-[^%z]-%-/\n$")
  if doc then head = head:gsub("/%-%-.-%-/\n$", function(d) return d:gsub("^/%-%-", "/-") end) end
  local tail = ns and ("\nend " .. ns .. "\n") or ""
  local relative = me .. "-steps.lean"
  local function try(bodies)
    local text, ranges = copies(head, statement, decl, bodies)
    write(TMP .. "/check/" .. relative, text .. tail)
    local out, rc = run_lean(TMP:gsub("^lean/", "") .. "/check/" .. relative)
    if rc ~= 0 and rc ~= 1 then return nil end
    return verdicts(out, TMP:gsub("^lean/", "") .. "/check/" .. relative, ranges)
  end
  if not needed(p) then return "dropped", nil, 0, 0 end
  local first = try({ "  skip" })
  if not first or not first[1].state then return "failed", nil, 0, 0 end
  local open, seen, tokens, rounds = { { body = "", state = first[1].state, score = 0 } }, { [first[1].state] = true }, 0, 0
  while #open > 0 and rounds < w.rounds and os.time() < stop do
    if not needed(p) then return "dropped", nil, rounds, tokens end
    table.sort(open, function(x, y) return x.score > y.score end)
    local node = table.remove(open, 1); rounds = rounds + 1
    local t, counts, order = TMP .. "/chat/" .. me, {}, {}
    write(t .. ".state", (node.state:match("^(.-)\n\n") or node.state) .. ":::")
    for _ = 1, STEP_TRIES do
      run("jq -n --arg m " .. q(w.model) .. " --rawfile s " .. q(t .. ".state") .. " '{model:$m, prompt:$s, temperature:" .. w.temperature
        .. ", max_tokens:" .. w.max_tokens .. "}' > " .. q(t .. ".req"))
      local live, rc = model_request(p, "curl -sS -D " .. q(t .. ".headers") .. " -m " .. w.timeout .. " " .. q(w.url .. "/completions") .. " -H 'content-type: application/json' -d @" .. q(t .. ".req") .. " > " .. q(t .. ".reply"))
      if not live then return "dropped", nil, rounds, tokens end
      local _, bad = run("jq -e '.choices[0].text' " .. q(t .. ".reply") .. " >/dev/null 2>&1")
      if rc ~= 0 or bad ~= 0 then return "service", nil, rounds, tokens, busy(read(t .. ".headers") or "") end
      tokens = tokens + (tonumber((run("jq -j '.usage.completion_tokens // 0' " .. q(t .. ".reply")))) or 0)
      local tactic = run("jq -j '.choices[0].text' " .. q(t .. ".reply")):gsub("^.*:::", ""):gsub("^%s+", ""):gsub("%s+$", "")
      local banned = refused(tactic)
      for _, x in ipairs({ "sorry", "admit", "axiom", "native_decide", "unsafe" }) do if tactic:find("%f[%w_]" .. x .. "%f[^%w_]") then banned = x end end
      if tactic ~= "" and not banned then
        if not counts[tactic] then order[#order + 1] = tactic end
        counts[tactic] = (counts[tactic] or 0) + 1
      end
    end
    local bodies = {}
    for i, tactic in ipairs(order) do bodies[i] = node.body .. "  " .. tactic:gsub("\n", "\n  ") .. "\n" end
    if not needed(p) then return "dropped", nil, rounds, tokens end
    local found = #bodies > 0 and try(bodies) or {}
    for i, v in ipairs(found) do
      if v.errors == 0 then
        local whole = file:sub(1, a - 1) .. ":= by\n" .. bodies[i] .. file:sub(b + 1)
        if lean(me, whole, ns .. "." .. decl) then return "proved", whole, rounds, tokens end
      elseif v.errors == 1 and v.state and not seen[v.state] then
        seen[v.state] = true
        -- Steps the model suggests often are followed first.
        open[#open + 1] = { body = bodies[i], state = v.state, score = node.score + math.log(counts[order[i]] / STEP_TRIES) }
      end
    end
  end
  return "failed", nil, rounds, tokens
end

-- An outline with gaps: Lean checks it, `extract_goal` states each gap, and each gap becomes a lemma of its own.
-- Then Lean checks that the outline closes the original goal with those lemmas, still unproved. Returns the number of
-- gaps, or nil and what to tell the model.
local MAX_OUTLINES, MAX_GAPS, MAX_DEPTH = 3, 6, 2
local function check_text(me, text)
  local file = TMP:gsub("^lean/", "") .. "/check/" .. me .. "-outline.lean"
  write("lean/" .. file, text)
  return (run_lean(file))
end
local function depth(p) local _, n = p:gsub("%.s%d+%.", ""); return n end
local function record_plan(id, parent, count, dropped)
  local gaps = {}
  for k = 1, count do gaps[k] = ('"sub/%s.%d"'):format(id, k) end
  local line = ('{"id":"%s","parent":"%s","gaps":[%s],"at":"%s","dropped":%s}\n')
    :format(id, name_of(parent), table.concat(gaps, ","), os.date("!%Y-%m-%dT%H:%M:%SZ"), tostring(dropped))
  local journal = DIR .. "/plans.jsonl"
  local out, rc = run("flock -o " .. q(TMP .. "/plans.lock") .. " sh -ec "
    .. q("printf '%s' " .. q(line) .. " >> " .. q(journal)))
  assert(rc == 0, "could not record swarm plan: " .. out)
end

-- Hold one lock across the index updates. Each rename gives readers a complete file.
local function append_indexes(lock, updates)
  local commands = {}
  for _, update in ipairs(updates) do
    local file, line = q(update[1]), q(update[2])
    local temporary = q(update[1] .. ".new")
    commands[#commands + 1] = "if [ -e " .. file .. " ]; then cat " .. file .. "; fi > " .. temporary
    commands[#commands + 1] = "printf '%s' " .. line .. " >> " .. temporary
    commands[#commands + 1] = "mv -f -- " .. temporary .. " " .. file
  end
  return "flock -o " .. q(lock) .. " sh -ec " .. q(table.concat(commands, "\n"))
end

local function try_sketch(me, p, file, a, b, decl, ns, text)
  if depth(p) >= MAX_DEPTH then return nil, "This lemma is already a part of a part: prove it in full, without `sorry`." end
  -- The worker holds the job lock for p through the count update and publication.
  local n = tonumber(read(TMP .. "/sketch/" .. key(p) .. ".count") or "0") or 0
  if n >= MAX_OUTLINES then return nil, "Enough outlines of this lemma are waiting: prove it in full, without `sorry`." end
  local body, err, helpers = proof_of((text:gsub("%f[%w_]sorry%f[^%w_]", "SKETCHGAP")), decl)
  if not body then return nil, err end
  if (helpers or ""):find("SKETCHGAP", 1, true) then return nil, "Helper lemmas must be fully proved; leave gaps only in the main proof." end
  body = body:gsub("SKETCHGAP", "sorry")
  local bad = refused((helpers or "") .. "\n" .. body)
  if bad then return nil, "The proof uses `" .. bad .. "`, which is not allowed." end
  local gaps = sketch.holes(body)
  if #gaps > MAX_GAPS then return nil, "Leave at most " .. MAX_GAPS .. " gaps." end
  local start = file:sub(1, a):find("\ntheorem [^\n]*" .. decl:gsub("%p", "%%%0"))
  local at = file:sub(1, start):match("()\n/%-%-.-%-/\n$") or start
  local head, statement, tail = file:sub(1, at), file:sub(at + 1, a - 1), file:sub(b + 1)
  -- The lemma itself is stated first, in the same words, so that a gap that is the whole lemma again is seen.
  local out = check_text(me, sketch.with_print(head) .. helpers .. "\n" .. statement .. ":= by\n  extract_goal\n"
    .. sketch.fill(body, function() return "extract_goal; sorry" end) .. "\n" .. tail)
  if out:find(": error", 1, true) then return nil, "Lean rejected the outline:\n" .. out:sub(1, 2500) end
  local said = sketch.extracted(out)
  local whole = table.remove(said, 1)
  local flat = function(x) return (x or ""):gsub("%s+", " ") end
  for _, st in ipairs(said) do
    if flat(st) == flat(whole) then return nil, "One gap of this outline is the whole lemma again. Prove some of it, and leave only the hard steps." end
  end
  if #said ~= #gaps then return nil, "Lean could not state the gaps of this outline. Prove the steps instead." end
  n = n + 1
  local prefix = key(p) .. ".s"
  for id in (read(DIR .. "/plans.jsonl") or ""):gmatch('"id"%s*:%s*"([^"]+)"') do
    if id:sub(1, #prefix) == prefix then
      local prior = tonumber(id:sub(#prefix + 1))
      if prior then n = math.max(n, prior + 1) end
    end
  end
  if n > MAX_OUTLINES then return nil, "Enough outlines of this lemma are recorded." end
  local id = prefix .. n
  local stubs, names = "", {}
  for k, st in ipairs(said) do names[k] = decl .. "_s" .. n .. "_" .. k; stubs = stubs .. sketch.stub(names[k], st) .. "\n" end
  local outline = head .. helpers .. "\n" .. stubs .. statement .. ":= by\n"
    .. sketch.fill(body, function(k) return "apply " .. names[k] .. " <;> assumption" end) .. "\n" .. tail
  local out2 = check_text(me, outline)
  if out2:find(": error", 1, true) then return nil, "With its gaps as lemmas, the outline does not close the goal:\n" .. out2:sub(1, 2000) end
  -- CentiLEAN: try to refute each gap before a model spends tokens on it (small values, then Lean confirms).
  -- The outline is registered either way, so a refuted one is counted; choose() holds its gaps back.
  local hit
  for k, st in ipairs(said) do
    local rec = centilean.attack("sub/" .. id .. "." .. k, head .. sketch.stub(names[k], st) .. tail, function(phase, text)
      local file = TMP:gsub("^lean/", "") .. "/check/" .. me .. "-attack-" .. phase .. ".lean"
      write("lean/" .. file, text)
      return (run_lean(file))
    end)
    centilean.record(rec)
    print(me, name_of(p), "gap " .. k .. ": " .. rec.outcome)
    if rec.outcome == "hit" and not hit then hit = "Gap " .. k .. " of this outline is false; Lean checked a counterexample (" .. rec.range:match("refuted at (.*)$") .. "). Write another outline whose gaps are true." end
  end
  write(TMP .. "/sketch/" .. key(p) .. ".count", tostring(n))
  write(TMP .. "/sketch/" .. id .. ".lean", outline)
  write(TMP .. "/sketch/" .. id .. ".head", head); write(TMP .. "/sketch/" .. id .. ".tail", tail)
  local parts = {}
  for k, st in ipairs(said) do
    local part = TMP .. "/sub/" .. id .. "." .. k .. ".lean"
    write(part, head .. sketch.stub(names[k], st) .. tail)
    write(TMP .. "/sketch/" .. id .. "." .. k .. ".stub", sketch.stub(names[k], st))
    parts[#parts + 1] = part .. "\n"
  end
  if hit then write(TMP .. "/sketch/" .. id .. ".failed", "") end
  record_plan(id, p, #said, hit ~= nil)
  local out, rc = run(append_indexes(TMP .. "/sketch.lock", {
    { TMP .. "/subs.txt", table.concat(parts) },
    { TMP .. "/sketches.txt", id .. "\t" .. p .. "\t" .. #said .. "\n" },
  }))
  assert(rc == 0, "could not publish sketch indexes: " .. out)
  if hit then return nil, hit end
  return #said
end

-- When every gap of an outline is proved, the outline with those proofs in place is checked as a whole.
local function assemble_all(commit)
  local progress = true
  while progress do
    progress = false
    for line in (read(TMP .. "/sketches.txt") or ""):gmatch("[^\n]+") do
      local id, parent, count = line:match("^(%S+)\t(%S+)\t(%d+)$")
      if id and not solved(parent) and not exists(TMP .. "/sketch/" .. id .. ".failed") then
        local head, tail, stubs, proved, ready = read(TMP .. "/sketch/" .. id .. ".head"), read(TMP .. "/sketch/" .. id .. ".tail"), {}, {}, true
        for k = 1, tonumber(count) do
          local part = TMP .. "/sub/" .. id .. "." .. k .. ".lean"
          local stub = read(TMP .. "/sketch/" .. id .. "." .. k .. ".stub")
          local name = stub:match("^theorem (%S+)")
          local done = solved(part) and sketch.middle(read(TMP .. "/solved/" .. key(part) .. ".lean"), head, tail)
          if not done then ready = false; break end
          stubs[name], proved[name] = stub, done
        end
        if ready then
          local whole = sketch.assemble(read(TMP .. "/sketch/" .. id .. ".lean"), stubs, proved)
          local file = lemma_text(parent, commit)
          local a = file:find(":= by\n  sorry\n", 1, true)
          local decl, ns = file:sub(1, a):match(".*\ntheorem ([^%s({%[:]+)"), file:match("\nnamespace (%S+)")
          local t0 = os.time()
          local ok = whole and lean("assembler", whole, ns .. "." .. decl)
          print("assembler", name_of(parent), ok and "the parts make a proof" or "the parts do not fit together")
          local f = assert(io.open(path(DIR .. "/attempts.jsonl"), "a"))
          f:write(('{"lemma":"%s","worker":"assembler","model":"assembled from %s parts","attempt":1,"result":"%s","rounds":1,"tokens":0,"cut_off":0,"too_slow":0,"seconds":%d,"at":"%s"}\n')
            :format(name_of(parent), count, ok and "proved" or "failed", os.time() - t0, os.date("!%Y-%m-%dT%H:%M:%SZ"))); f:close()
          if ok then accept("assembler", parent, whole); progress = true end
          -- A failed outline is not tried again: mark it by its id.
          if not ok then
            record_plan(id, parent, tonumber(count), true)
            write(TMP .. "/sketch/" .. id .. ".failed", "")
          end
        end
      end
    end
  end
end

local JOB_BUSY = 75
local function reserve(lock, command)
  local _, status, code = os.execute("cd " .. q(ROOT) .. " && flock -n -E " .. JOB_BUSY
    .. " -o " .. q(lock) .. " " .. command)
  return status == "exit" and code or 128 + code
end

local function worker(me, stop, commit, job, expected_try)
  math.randomseed(os.time(), #me)
  local fleet = DIR .. "/fleet.json"
  local get = function(k, d) return field(fleet, ".workers[]|select(.name==" .. '"' .. me .. '"' .. ")|." .. k .. " // " .. d) end
  local w = { model = get("model", '""'), url = get("url", '"http://inference:13305/api/v1"'), style = get("style", '"chat"'),
    rounds = tonumber(get("rounds", "2")), attempts = tonumber(get("attempts", "1")), after = tonumber(get("after", "0")),
    max_tokens = tonumber(get("max_tokens", "8000")), temperature = get("temperature", "0.6"), timeout = tonumber(get("timeout_s", "1800")),
    notes = get("reads_notes", "false") == "true", complete = get("complete", "null") ~= "null" and get("complete", '""') or nil, sketch = get("sketch", "false") == "true", strict = get("strict", "false") == "true", extra = field(fleet, ".workers[]|select(.name==" .. '"' .. me .. '"' .. ")|(.extra // {})|tojson") }
  assert(w.style == "auto" or allowed(w.url), "only the Tillandsias inference service or the forge's router is allowed")
  if w.style == "auto" then w.rounds, w.attempts = #AUTOMATIC, 1 end
  local failures, waiting, busy = 0, false, {}
  if not job then
    assert(select(2, run("mkdir -p " .. q(TMP .. "/jobs"))) == 0)
    while os.time() < stop do
      local p, attempt = choose(me, w, busy)
      if not p and not next(busy) then break end
      if not p or attempt == "later" then
        busy = {}
        run("sleep 5")
      elseif w.style ~= "auto" and w.style ~= "replay" and not loaded(w) then
        if not waiting then print(me, "waiting for its model to be loaded"); waiting = true end
        run("sleep 30")
      else
        waiting = false
        local command = "lua " .. q(path("scripts/swarm.lua")) .. " job " .. q(me)
          .. " " .. stop .. " " .. q(commit) .. " " .. q(p) .. " " .. attempt
        local rc = reserve(TMP .. "/jobs/" .. key(p) .. ".lock", command)
        if rc == JOB_BUSY then
          busy[p] = true
        else
          busy = {}
          if rc == 3 then
            failures = failures + 1
            if failures == 3 then os.exit(3) end
            run("sleep 30")
          elseif rc == 0 then
            failures = 0
          else
            error("swarm job failed with exit status " .. rc .. ": " .. p)
          end
        end
      end
    end
    return
  end
  -- Recheck after acquiring the lock: another worker may have finished since selection.
  local p, try = job, expected_try
  local mine = count_history(read(DIR .. "/attempts.jsonl"), me)
  if os.time() >= stop or (mine[name_of(p)] or 0) + 1 ~= try or not needed(p) or not ready(p) then
    return
  end
  local name = name_of(p)
  local file, rc = lemma_text(p, commit); assert(rc == 0 and file, "no such file: " .. p)
  local a, b = file:find(":= by\n  sorry\n", 1, true); assert(a, "expected one sorry in " .. p)
  local decl = file:sub(1, a):match(".*\ntheorem ([^%s({%[:]+)")
  local ns = file:match("\nnamespace (%S+)")
  local doc_text = file:match("Paper proof%.(.-)%-/") or ""
  slow = 0
  local t0, tokens, cut, rounds, result, pause, credit = os.time(), 0, 0, 0, "failed", nil, nil
  local messages
  if w.style == "steps" then
    local whole
    result, whole, rounds, tokens, pause = steps(me, w, p, file, a, b, decl, ns, stop)
    if result == "proved" then result = accept(me, p, whole) end
  elseif w.style ~= "auto" then
    local system, task = prompts.request(w.model, file, doc_text, SYSTEM)
    task = task .. experts(file:sub(1, a - 1):match("\n(theorem .*)$") .. " " .. doc_text:sub(1, 250))
    local notes = w.notes and read(TMP .. "/notes/" .. key(p))
    if notes then task = task .. "\n\nA colleague's last try, which Lean rejected. Use what is right in it, or take another way:\n" .. notes end
    messages = add(me, system and add(me, "[]", "system", system) or "[]", "user", task)
  end
  for round = 1, w.style == "steps" and 0 or w.rounds do
    if not needed(p) then result = "dropped"; break end
    rounds = round
    local body, err, helpers, text
    if w.style == "auto" then body, helpers = AUTOMATIC[round], ""
    else
      local n, reason
      if w.style == "replay" then text, n, reason = read(TMP .. "/replay/" .. me .. "/" .. key(p) .. "." .. try .. ".txt") or read(TMP .. "/replay/" .. me) or "", 0, "stop"
      else text, n, reason, pause = ask(me, w, messages, p) end
      tokens = tokens + n
      if not text then result = reason == "dropped" and "dropped" or "service"; break end
      if not needed(p) then result = "dropped"; break end
      if reason == "length" then cut = cut + 1 end
      body, err, helpers = proof_of(text, decl)
      local bad = body and refused((helpers or "") .. "\n" .. body)
      if bad then body, err = nil, "The proof uses `" .. bad .. "`, which is not allowed." end
      if not body and w.sketch and err and err:find("`sorry`", 1, true) then
        local parts, why = try_sketch(me, p, file, a, b, decl, ns, text)
        if parts then result = "sketched"; print(me, name, "outline accepted, " .. parts .. " gaps are now lemmas of their own"); break end
        err = why
      end
    end
    if body then
      local start = file:sub(1, a):find("\ntheorem [^\n]*" .. decl:gsub("%p", "%%%0"))
      local at = file:sub(1, start):match("()\n/%-%-.-%-/\n$") or start
      local whole = file:sub(1, at) .. helpers .. "\n" .. file:sub(at + 1, a - 1) .. ":= by\n" .. body .. "\n" .. file:sub(b + 1)
      local ok, out = lean(me, whole, ns .. "." .. decl)
      if ok then
        result = accept(me, p, whole)
        if w.style == "replay" and result == "proved" then credit = w.complete or w.model end
        break
      end
      err = "Lean rejected it:\n" .. out:sub(1, 2500)
      if w.style ~= "auto" then write(TMP .. "/notes/" .. key(p), "```lean\n" .. (helpers .. "\n" .. body):sub(1, 4000) .. "\n```\n" .. err:sub(1, 1500)) end
    end
    if text then
      messages = add(me, messages, "assistant", text:gsub("<think>.-</think>", ""):sub(1, 6000))
      messages = add(me, messages, "user", err .. (round < w.rounds and experts(question_after(err)) or "")
        .. "\nFix the proof and reply with the whole corrected proof in one ```lean block.")
    end
  end
  if (result == "failed" or result == "service") and not needed(p) then result = "dropped" end
  if result == "service" and pause then
    print(me, name, "no room for the model right now, waiting " .. pause .. " s")
    run("sleep " .. pause)
  elseif result == "service" then
    -- Says nothing about the model, so no attempt is recorded. Three in a row end this worker.
    print(me, name, "no answer from the inference service")
    os.exit(3)
  else
    local f = assert(io.open(path(DIR .. "/attempts.jsonl"), "a"))
    f:write(('{"lemma":"%s","worker":"%s","model":"%s","attempt":%d,"result":"%s","rounds":%d,"tokens":%d,"cut_off":%d,"too_slow":%d,"seconds":%d,"at":"%s"}\n')
      :format(name, me, credit or w.model, try, result, rounds, tokens, cut, slow, os.time() - t0, os.date("!%Y-%m-%dT%H:%M:%SZ"))); f:close()
    print(me, name, "attempt " .. try, result, rounds .. " rounds", tokens .. " tokens", (os.time() - t0) .. " s")
  end
end

-- Puts one accepted proof into the project and pushes it. Only a file that still holds the sorry is replaced.
local function publish(p, commit)
  local proof, before = read(TMP .. "/solved/" .. key(p) .. ".lean"), run("git show " .. q(commit .. ":" .. p))
  local now = read(p)
  if now ~= before and now ~= proof then return end          -- someone else changed it: leave it alone
  local _, same = run("git diff --quiet HEAD -- " .. q(p))
  if now == proof and same == 0 then return end              -- already committed
  local known = (read(DIR .. "/attempts.jsonl") or ""):find('"lemma":"' .. name_of(p) .. '","[^\n]*"result":"proved"')
  if not known then return end                               -- the worker has not written its record yet
  if run("git branch --show-current"):gsub("%s", "") ~= "work/0889-runs" then print("not on work/0889-runs, not committing"); return end
  write(p, proof)
  local who = run("jq -rs --arg l " .. q(name_of(p)) .. " '[.[]|select(.lemma==$l and .result==\"proved\")][0].model // \"\"' " .. q(DIR .. "/attempts.jsonl")):gsub("%s+$", "")
  local cloud = who:find("cloud", 1, true) ~= nil
  local credit = (who == "" or who == "none") and "Lean's own tactics, without a model, on our own hardware"
    or who:match("^assembled") and ("the swarm, " .. who .. " that its workers proved one by one")
    or cloud and who or (who .. ", on our own hardware")
  local message = (cloud and "Cloud planner proves " or "Local swarm proves ") .. name_of(p) .. "\n\nFound by " .. credit
    .. ". Lean accepts it with the standard axioms.\n\n"
    .. "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>\nClaude-Session: https://claude.ai/code/session_01ALj27Rbe9Ca5zFUntwDPKP\n"
  write(TMP .. "/message", message)
  local out, rc = run("lua scripts/journal.lua lint >/dev/null && git add " .. q(p) .. " " .. q(DIR) .. " && git commit -q -F " .. q(TMP .. "/message")
    .. " -- " .. q(p) .. " " .. q(DIR) .. " && git push -q origin work/0889-runs 2>&1")
  print(rc == 0 and "PUBLISHED" or "commit or push failed, will need a look", name_of(p), rc == 0 and "" or out:sub(-300))
  -- Lemmas that import this one are checked against its compiled form: build it now, or they would still see `sorry`.
  local module = p:gsub("^lean/", ""):gsub("%.lean$", ""):gsub("/", ".")
  -- Build every module of the same problem: a file that imports this one, even through another, is compiled again.
  local dir, mods = p:match("^(.*)/[^/]+%.lean$"), { q(module) }
  for f in (run("ls " .. q(dir)) or ""):gmatch("([%w_]+)%.lean") do
    mods[#mods + 1] = q((dir .. "/" .. f):gsub("^lean/", ""):gsub("/", "."))
  end
  local built, brc = run("cd lean && timeout 1800 lake build " .. table.concat(mods, " ") .. " 2>&1 | tail -3")
  print(brc == 0 and "BUILT" or "build failed", module, brc == 0 and "" or built)
end

local commands = {}
function commands.start()
  local minutes = tonumber(arg[2] or "25")
  local commit = read(TMP .. "/commit")
  run("mkdir -p " .. TMP .. "/sketch " .. TMP .. "/sub " .. TMP .. "/replay " .. TMP .. "/solved " .. TMP .. "/notes " .. TMP .. "/chat " .. TMP .. "/check " .. TMP .. "/log")
  if not commit then commit = run("git rev-parse HEAD"):gsub("%s", ""); write(TMP .. "/commit", commit) end
  local names = run("jq -r '.workers[]|select(.off|not)|.name' " .. q(DIR .. "/fleet.json"))
  local pids = {}
  for me in names:gmatch("[^\n]+") do
    local pid = run("lua " .. q(arg[0]) .. " worker " .. q(me) .. " " .. minutes .. " " .. commit .. " >> " .. q(TMP .. "/log/" .. me) .. " 2>&1 < /dev/null & echo $!")
    pids[#pids + 1] = pid:match("%d+")
  end
  while true do
    local _, alive = run("r=1; for p in " .. table.concat(pids, " ") .. "; do grep -q '^State:[[:space:]]*[^Z[:space:]]' /proc/$p/status 2>/dev/null && r=0; done; (exit $r)")
    assemble_all(commit)
    if not TRIAL then for _, p in ipairs(lemmas) do if solved(p) then publish(p, commit) end end end
    if alive ~= 0 then break end
    run("sleep 10")
  end
  commands.report()
end
function commands.needed() os.exit(needed(arg[2]) and 0 or 1) end
function commands.worker() worker(arg[2], os.time() + 60 * tonumber(arg[3]), arg[4]) end
function commands.job() worker(arg[2], tonumber(arg[3]), arg[4], arg[5], tonumber(arg[6])) end
function commands.report()
  local f = q(DIR .. "/attempts.jsonl")
  print("worker | attempts | proved | dropped | replies cut off | tokens | minutes")
  io.write((run("jq -rs 'group_by(.worker)[]|[.[0].worker, length, (map(select(.result==\"proved\"))|length), (map(select(.result==\"dropped\"))|length), "
    .. "(map(.cut_off)|add), (map(.tokens)|add), ((map(.seconds)|add)/60|floor)]|join(\" | \")' " .. f)))
  local n = 0
  for _, p in ipairs(lemmas) do if solved(p) then n = n + 1 end end
  print(("\n%d of %d lemmas proved"):format(n, #lemmas))
  io.write((run("jq -rs '[.[]|select(.result==\"proved\")][]|[.lemma,.worker,.at]|join(\" | \")' " .. f)))
end
commands["self-test"] = function()
  -- Run the competing process while the first process still holds the same lock.
  local lock = os.tmpname()
  local first = reserve(lock, "sh -c " .. q(
    "flock -n -E " .. JOB_BUSY .. " " .. q(lock) .. " true; test $? -eq " .. JOB_BUSY))
  local after = reserve(lock, "true")
  os.remove(lock)
  assert(first == 0 and after == 0, "a job lock must exclude a second process and release on exit")
  print("ok: job reservations exclude a second process and release on exit")
  local _, mkdir_rc = run("mkdir -p " .. q(TMP))
  assert(mkdir_rc == 0)
  local directory, mktemp_rc = run("mktemp -d " .. q(TMP .. "/index-test.XXXXXX"))
  assert(mktemp_rc == 0)
  directory = directory:gsub("%s+$", "")
  local index = directory .. "/index"
  local function publish(line)
    return append_indexes(index .. ".lock", { { index, line }, { index .. ".second", line } })
  end
  local _, published = run(publish("first\n") .. " & first=$!\n"
    .. publish("second\n") .. " & second=$!\nwait \"$first\" && wait \"$second\"")
  local lines, mirror = read(index), read(index .. ".second")
  os.remove(path(index))
  os.remove(path(index .. ".second"))
  os.remove(path(index .. ".lock"))
  os.remove(path(directory))
  assert(published == 0 and lines == mirror and (lines == "first\nsecond\n" or lines == "second\nfirst\n"),
    "both sketch writers must publish complete indexes in the same order")
  print("ok: two sketch writers publish complete indexes in the same order")
  local mine, all = count_history([[
{"lemma":"P/A","worker":"one","result":"dropped"}
{"lemma":"P/A","worker":"one","result":"sketched"}
{"lemma":"P/A","worker":"assembler","result":"ok"}
{"lemma":"P/B","worker":"one","result":"fail"}
{"lemma":"P/B","worker":"two","result":"fail"}
]], "one")
  assert(mine["P/A"] == nil and all["P/A"] == nil)
  assert(mine["P/B"] == 1 and all["P/B"] == 2)
  print("ok: only worker proof attempts count toward scheduling history")
  local function check(what, ok) print((ok and "ok: " or "FAIL: ") .. what); if not ok then os.exit(1) end end
  check("a block is read", proof_of("x\n```lean\ntheorem t : True := by\n  trivial\n```", "t") == "  trivial")
  check("sorry is refused", proof_of("```lean\ntheorem t : True := by\n  sorry\n```", "t") == nil)
  check("running code is refused", refused("  run_tac foo") == "run_tac" and refused("  simp") == nil)
  check("ordinary names pass", refused("  exact Polynomial.eval x p") == nil and refused("  #eval 1") == "#eval")
  run("mkdir -p " .. TMP)
  write(TMP .. "/stream-test", 'data: {"choices":[{"delta":{"role":"assistant","content":null},"finish_reason":null}]}\n\ndata: {"choices":[{"delta":{"content":"a\\nb"},"finish_reason":null}]}\n\n'
    .. 'data: {"choices":[{"delta":{"content":"c"},"finish_reason":"length"}]}\n\ndata: {"choices":[],"usage":{"completion_tokens":7}}\n\ndata: [DONE]\n\n')
  check("a streamed answer is put together", join_stream(TMP .. "/stream-test"):gsub("%s+$", "") == '{"text":"a\\nbc","finish":"length","tokens":7}')
  write(TMP .. "/stream-test", 'data: {"choices":[{"delta":{"content":"a"},"finish_reason":null}]}\n\n')
  check("a broken-off answer has no finish reason", join_stream(TMP .. "/stream-test"):find('"finish":""', 1, true) ~= nil)
  local text, ranges = copies("import X\n\n", "theorem t (n : Nat) : n = n ", "t", { "  skip", "  rfl", "  bad" })
  check("copies get their own names and lines", text:find("theorem t_try3 ", 1, true) ~= nil and ranges[1][1] == 3 and ranges[2][1] == 6)
  local v = verdicts("a.lean:3:30: error: unsolved goals\nn : Nat\n⊢ n = n\na.lean:6:1: warning: unused\na.lean:10:2: error: unknown tactic", "a.lean", ranges)
  check("Lean's messages go to the right copy", v[1].errors == 1 and v[1].state == "n : Nat\n⊢ n = n" and v[2].errors == 0 and v[3].errors == 1 and not v[3].state)
  check("only our own addresses are allowed", allowed("http://inference:13305/api/v1") and allowed("http://localhost:13306/v1")
    and not allowed("http://localhost:13306.example.org/v1") and not allowed("http://localhost:8080/v1") and not allowed("http://inference.example.org/v1"))
  check("a full pool means waiting", busy("HTTP/1.1 503 Service Unavailable\r\nRetry-After: 20\r\n") == 20
    and busy("HTTP/1.1 503 Service Unavailable\r\n") == nil and busy("HTTP/1.1 200 OK\r\nRetry-After: 20\r\n") == nil)
  local sys, ask_goedel = prompts.request("Goedel-Prover-V2-8B", "F\n", "", "G")
  check("Goedel and Pythagoras get their trained request", sys == nil and ask_goedel:find("^Complete the following Lean 4 code:\n\n```lean4\nF\n```") ~= nil
    and select(2, prompts.request("Pythagoras-Prover-4B", "F\n", "", "G")) == ask_goedel)
  local ks, ku = prompts.request("Kimina-Prover-Distill-8B", "F\n", " two\n words ", "G")
  check("Kimina gets its own", ks:find("expert in mathematics", 1, true) ~= nil and ku:find("# Problem:two words\n# Formal statement:\n```lean4\nF", 1, true) ~= nil)
  check("others get our instructions", prompts.request("Qwen3.5-4B", "F\n", "", "G") == "G")
  -- Until the comparison script uses the same file, its wording for Goedel must not drift from ours.
  check("same words as in the comparison", source:find("provide a detailed proof plan outlining the main proof steps and strategies.", 1, true) ~= nil or source:find("prompts.lua", 1, true) ~= nil)
  check("a Lean that did not start is not a rejected proof", lean_run.not_started("", 69) and lean_run.not_started("lean: runtime_unavailable: x", 1) and not lean_run.not_started("a.lean:1:1: error: x", 1))
  local codes, n = { 124, 0, 124, 0 }, 0
  local fake = function(cmd) if cmd:find("sleep", 1, true) or cmd:find("printf", 1, true) then return "", 0 end; n = n + 1; return "", codes[n] end
  local info = {}
  local out = lean_run.check(fake, "x.lean", 1, "", info)
  check("out of time twice on a healthy computer is the proof's fault", info.slow and out:find("ran out of time", 1, true) ~= nil)
  codes, n, info = { 124, 124, 0 }, 0, {}
  check("out of time on a slow computer is checked again", lean_run.check(fake, "x.lean", 1, "", info) == "" and not info.slow)
  sketch.self_test(check)
  check("a lemma waits for the proof files it imports", ready("lean/.lake/x.lean") and not ready("x.lean", "\nimport LeanBoard.Proofs.Nope.Missing\n") and ready("x.lean", "\nimport LeanBoard.Defs.Erdos269\n"))
  check("worker gate holds an unreachable gap and admits a live goal",
    not needed("lean/.lake/sub/Fixture/Held.lean", {}, {})
    and needed("lean/.lake/sub/Fixture/Live.lean", {}, { ["Fixture/Live"] = true }))
  check("ranks compare in order", better({ 0, 2 }, { 1, 0 }) and not better({ 1, 0 }, { 0, 2 }) and not better({ 1, 1 }, { 1, 1 }))
  local listed = parse_lemmas("# Open lemmas\nA/First.lean\n\nB/Second.lean\n")
  check("lemma lists preserve order and skip comments and empty lines",
    #listed == 2 and listed[1] == "A/First.lean" and listed[2] == "B/Second.lean")
  check("a missing lemma list is empty", #parse_lemmas(nil) == 0)
end
local c = commands[arg[1] or "report"]
if not c then io.stderr:write("unknown command\n"); os.exit(2) end
c()
