#!/usr/bin/env lua
-- Lets a model on this computer try lemmas that still end in `sorry`, with Lean's errors as feedback.
--
--   lua scripts/local_prover.lua <model> <base url> <results.jsonl> <commit>:<path> ...
--
-- Each lemma file is read from git, as a cloud prover was given it. Only the text after `:= by`
-- is replaced, so the model cannot change the statement. A lemma counts as proved when Lean
-- accepts the file with the three standard axioms. Finished lemmas are skipped on a rerun.
-- Nothing leaves this computer. Results hold counts only, no proof text.
--
-- LEMMA_FINDER="<command>" turns on the Mathlib lemma finder: the model gets matching lemmas before
-- its first try and again after each error. The command is called with `search "<question>" -k 8`.
--
-- ROUNDS tries with feedback make one attempt; SAMPLES independent attempts are made per lemma, so
-- that "solved in k attempts" can be counted. MINUTES stops a run; finished attempts are kept.
local ROUNDS = tonumber(os.getenv("ROUNDS") or "3")
local SAMPLES = tonumber(os.getenv("SAMPLES") or "1")
local MAX_TOKENS = math.floor(tonumber(os.getenv("MAX_TOKENS") or "8000"))
local DEADLINE = os.time() + 60 * tonumber(os.getenv("MINUTES") or "600")
local FINDER = os.getenv("LEMMA_FINDER") or ""
local model, url, results = arg[1], arg[2], arg[3]
assert(url and url:match("^http://inference:"), "only the local inference service is allowed")
local ROOT = arg[0]:match("^(.*)/scripts/[^/]+$") or "."
local TMP = "lean/.lake/tmp-local"
if not results:match("^/") then results = ROOT .. "/" .. results end
io.stdout:setvbuf("no")
local function q(s) return "'" .. s:gsub("'", "'\\''") .. "'" end
local function run(cmd)
  local p = io.popen("cd " .. q(ROOT) .. " && " .. cmd .. "; echo \"rc=$?\""); local s = p:read("a"); p:close()
  local body, rc = s:match("^(.*)rc=(%d+)%s*$")
  return body, tonumber(rc)
end
local function write(path, s) local f = assert(io.open(path, "w")); f:write(s); f:close() end
run("mkdir -p " .. TMP)
local prompts = dofile(ROOT .. "/scripts/prompts.lua")
local tag = model:gsub("[^%w]", "_")
local base = ROOT .. "/" .. TMP .. "/" .. tag

local SYSTEM = "You are an expert in Lean 4 and Mathlib. You are given a Lean file with one theorem whose proof is `sorry`. "
  .. "Reply with one ```lean code block that holds only the tactic proof that goes after `:= by`, indented by two spaces. "
  .. "Do not repeat the theorem. Do not use sorry, axioms or native_decide. "
  .. "Write Lean 4 syntax: no commas between tactics, `⟨a, b⟩` for pairs, names like Nat.Prime and Finset.sum_le_sum."

local function ask(messages)
  write(base .. ".msgs", messages)
  local req = "jq -n --arg m " .. q(model) .. " --slurpfile x " .. q(TMP .. "/" .. tag .. ".msgs")
    .. " '{model:$m, messages:$x[0], temperature:0.6, max_tokens:'" .. MAX_TOKENS .. "'}' | curl -sS -m 600 " .. q(url .. "/chat/completions")
    .. " -H 'content-type: application/json' -d @- > " .. q(TMP .. "/" .. tag .. ".reply")
  run(req)
  -- A lost connection or a server error says nothing about the model: stop, and record no attempt.
  local _, bad = run("jq -e '.choices[0].message' " .. q(TMP .. "/" .. tag .. ".reply") .. " > /dev/null 2>&1")
  if bad ~= 0 then print("stopped: no answer from the inference service; this attempt is not recorded"); os.exit(3) end
  local text = run("jq -j '.choices[0].message.content // empty' " .. q(TMP .. "/" .. tag .. ".reply"))
  local tokens = run("jq -j '.usage.total_tokens // 0' " .. q(TMP .. "/" .. tag .. ".reply"))
  return text, tonumber(tokens) or 0
end
local function add(messages, role, text)
  write(base .. ".txt", text); write(base .. ".msgs", messages)
  return (run("jq -c --arg r " .. role .. " --rawfile t " .. q(TMP .. "/" .. tag .. ".txt") .. " '. + [{role:$r, content:$t}]' " .. q(TMP .. "/" .. tag .. ".msgs")))
end

-- Lemmas Lean confirms, for a question in words or Lean. Returns "" when the finder is off or refuses.
local lookups, hits = 0, 0
local function experts(question)
  if FINDER == "" then return "" end
  lookups = lookups + 1
  local out, rc = run("timeout 120 " .. FINDER .. " search " .. q(question:gsub("%s+", " "):sub(1, 600)) .. " -k 8 2>/dev/null")
  if rc ~= 0 or out:find("^unsupported") or out:find("^not%-ready") or out:match("^%s*$") then return "" end
  hits = hits + 1
  return "\n\nMathlib lemmas that may help (Lean confirms that they exist):\n" .. out:sub(1, 3000)
end
-- What to look up after an error: unknown names first, then the goal Lean could not close.
local function question_after(err)
  local name = err:match("[Uu]nknown [%a ]*`([^`]+)`") or err:match("[Uu]nknown [%a ]*\x27([^\x27]+)\x27")
  if name then return (name:gsub("[%._]", " ")) end
  return err:match("⊢ ([^\n]+)")
end

-- The proof in a reply: the last complete code block. Models answer with bare tactics or with a whole file;
-- from a file we take the proof of our theorem, and helper lemmas written before it. The statement itself
-- is never taken from the model.
local FORBIDDEN = { "sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern" }
local NOT_IN_HELPERS = { "notation", "macro", "syntax", "elab", "instance", "def", "abbrev", "structure", "inductive",
  "class", "open", "variable", "universe", "set_option", "attribute", "namespace", "section", "import", "opaque" }
local function word(s, w) return s:find("%f[%w_]" .. w .. "%f[^%w_]") ~= nil end
local function proof_of(text, decl)
  text = text:gsub("<think>.-</think>", "")
  local block
  for b in text:gmatch("```lean4?[ \t]*\n(.-)```") do block = b end
  if not block then for b in text:gmatch("```[ \t]*\n(.-)```") do block = b end end
  if not block then return nil, "The reply held no complete ```lean code block. Keep the plan short, so that the code fits." end
  block = "\n" .. block
  local helpers, body = "", block
  local plain = decl:gsub("%p", "%%%0")
  local i = block:find("\n[%w ]*theorem%s+[%w_.]*" .. plain .. "%f[^%w_.']") or block:find("\n[%w ]*lemma%s+[%w_.]*" .. plain .. "%f[^%w_.']")
  if i then
    body = block:sub(i):match(":= by[ \t]*\n?(.*)$")
    if not body then return nil, "The proof of " .. decl .. " must start with `:= by`." end
    helpers = block:sub(1, i):gsub("/%-.-%-/", ""):gsub("%-%-[^\n]*", "")
    helpers = helpers:gsub("\nimport [^\n]*", ""):gsub("\nopen [^\n]*", ""):gsub("\nset_option [^\n]*", ""):gsub("\nnamespace [^\n]*", "")
    helpers = helpers:match("\n(p?r?i?v?a?t?e? ?theorem%s.*)$") or helpers:match("\n(p?r?i?v?a?t?e? ?lemma%s.*)$") or ""
    for _, w in ipairs(NOT_IN_HELPERS) do if word(helpers, w) then return nil, "Only lemmas may be added before the theorem, not `" .. w .. "`." end end
  end
  body = body:gsub("\nend [%w_.]+.*$", ""):gsub("\n#%a.*$", ""):gsub("^%s*\n", ""):gsub("^%s*by[ \t]*\n", ""):gsub("%s+$", "")
  for _, w in ipairs(FORBIDDEN) do if word(helpers .. "\n" .. body, w) then return nil, "The proof uses `" .. w .. "`, which is not allowed." end end
  if ("\n" .. body):find("\n%s*theorem ") or ("\n" .. body):find("\n%s*lemma ") then return nil, "Put helper lemmas before the theorem." end
  if body:match("^%s*$") then return nil, "The code block held no proof." end
  if not body:match("^%s") then body = "  " .. body:gsub("\n", "\n  ") end
  return body, nil, helpers
end

for sample = 1, SAMPLES do for i = 4, #arg do
  if os.time() > DEADLINE then print("time is up"); os.exit(0) end
  local commit, path = arg[i]:match("^(%x+):(.+)$")
  local name = path:match("([^/]+/[^/]+)%.lean$")
  local done = run("grep -c " .. q('"lemma":"' .. name .. '","model":"' .. model .. '","sample":' .. sample .. ",") .. " " .. q(results) .. " 2>/dev/null")
  if (tonumber(done) or 0) == 0 then
    local file, rc = run("git show " .. q(commit .. ":" .. path)); assert(rc == 0, "no such file: " .. arg[i])
    local a, b = file:find(":= by\n  sorry\n", 1, true); assert(a, "expected one sorry in " .. path)
    local decl = file:sub(1, a):match(".*\ntheorem ([^%s({%[:]+)")
    local ns = file:match("\nnamespace (%S+)")
    local t0, tokens, proved, used, why = os.time(), 0, false, 0, ""
    -- Each prover gets the request it was trained on; the others get our instructions.
    local doc = file:match("Paper proof%.(.-)%-/") or ""
    local system, task = prompts.request(model, file, doc, SYSTEM)
    local messages = system and add("[]", "system", system) or "[]"
    lookups, hits = 0, 0
    messages = add(messages, "user", task .. experts(file:sub(1, a - 1):match("\n(theorem .*)$") .. " " .. doc:sub(1, 250)))
    for round = 1, ROUNDS do
      used = round
      local text, n = ask(messages); tokens = tokens + n
      local body, err, helpers = proof_of(text, decl)
      if body then
        local out
        local start = file:sub(1, a):find("\ntheorem [^\n]*" .. decl:gsub("%p", "%%%0"))
        local doc = file:sub(1, start):match("()\n/%-%-.-%-/\n$")
        local at = doc or start
        write(base .. ".lean", file:sub(1, at) .. helpers .. "\n" .. file:sub(at + 1, a - 1) .. ":= by\n" .. body .. "\n" .. file:sub(b + 1) .. "\n#print axioms " .. ns .. "." .. decl .. "\n")
        -- When Lean itself cannot start (exit 69), that says nothing about the proof: try again, then stop.
        for try = 1, 6 do
          local code
          out, code = run("cd lean && timeout 180 lake env lean " .. q(".lake/tmp-local/" .. tag .. ".lean") .. " 2>&1")
          if code ~= 69 and not out:find("refused:lean:", 1, true) and not out:find("runtime_unavailable", 1, true) then break end
          if try == 6 then print("stopped: Lean does not start; this attempt is not recorded"); os.exit(3) end
          run("sleep " .. 10 * try)
        end
        local ax = out:match("depends on axioms: %[([^%]]*)%]")
        local clean = out:find("does not depend on any axioms", 1, true) ~= nil
        if ax then clean = true; for x in ax:gmatch("[^,%s]+") do if x ~= "propext" and x ~= "Classical.choice" and x ~= "Quot.sound" then clean = false end end end
        if clean and not out:find(": error", 1, true) then proved = true; break end
        err = "Lean rejected it:\n" .. out:gsub("%.lake/tmp%-local/", ""):sub(1, 2500)
        why = out:match("error[^\n]*") or "rejected"
      else why = err end
      messages = add(messages, "assistant", text:sub(1, 6000))
      local ask_for = round < ROUNDS and question_after(err)
      messages = add(messages, "user", err .. (ask_for and experts(ask_for) or "")
        .. "\nFix the proof and reply with the whole corrected proof in one ```lean block.")
    end
    local f = assert(io.open(results, "a"))
    f:write(('{"lemma":"%s","model":"%s","sample":%d,"proved":%s,"rounds":%d,"tokens":%d,"seconds":%d,"experts":%s,"lookups":%d,"lookups_answered":%d}\n'):format(name, model, sample, tostring(proved), used, tokens, os.time() - t0, tostring(FINDER ~= ""), lookups, hits)); f:close()
    print(name, model, "attempt " .. sample, proved and "PROVED" or "not proved", used .. " rounds", tokens .. " tokens", (os.time() - t0) .. " s", proved and "" or why:sub(1, 120))
  end
end end
