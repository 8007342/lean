#!/usr/bin/env lua
-- Who works on which open lemma, and how outlines from another forge reach the local swarm.
--
--   lua scripts/claims.lua                                    list open lemmas with their live and expired claims
--   lua scripts/claims.lua claim <Problem/Lemma> <A|B|C> <tool> <model>   write a claim that lasts two hours
--   lua scripts/claims.lua import <branch> <worker> <folder>  save the branch's outlines as answers for a replay worker
--   lua scripts/claims.lua self-test
--
-- Claims are read from the working tree and from every origin/work/* branch, so run `git fetch` first.
-- A claim is advice, not a lock: Lean decides. See plan/cloud-and-local.md, section 4.
-- <folder> is the swarm's replay folder; `import` writes <folder>/<worker>/<Problem>__<Lemma>.<n>.txt.
-- It takes only files that keep the locked statement of `dev` and still have gaps, and it never runs them.

local ROOT = arg[0]:match("^(.*)/scripts/[^/]+$") or "."
local CLAIMS, PROOFS, HOLE = "lean/journal/claims/", "lean/LeanBoard/Proofs/", ":= by\n  sorry\n"
local HOURS = 2

local function q(s) return "'" .. tostring(s):gsub("'", "'\\''") .. "'" end
local function die(msg) io.stderr:write("error: " .. msg .. "\n"); os.exit(1) end
local function run(cmd)
  local p = io.popen("cd " .. q(ROOT) .. " && " .. cmd .. " 2>/dev/null"); local s = p:read("a")
  return s, p:close() == true
end
local function git(args) return run("git " .. args) end
local function read(p) local f = io.open(p); if not f then return nil end; local s = f:read("a"); f:close(); return s end
local function lines(s) return s:gmatch("[^\n]+") end
local function stamp(t) return os.date("!%Y-%m-%dT%H:%MZ", t) end
local function plain(s) return not s:find('[%c"\\]') end

-- A claim file is one flat JSON object of strings.
local function parse(text)
  local c = {}
  for k, v in text:gmatch('"([%w_]+)"%s*:%s*"([^"\\]*)"') do c[k] = v end
  if c.lemma and c.lemma:match("^[%w_]+/[%w_]+$") and (c.expires or ""):match("^%d%d%d%d%-%d%d%-%d%dT%d%d:%d%d") then return c end
end
-- UTC times written the same way sort as text.
local function live(c, now) return c.expires:sub(1, 16) > now:sub(1, 16) end

local function open_lemmas()
  local out = {}
  for p in lines((run("find " .. PROOFS .. " -name '*.lean' | LC_ALL=C sort"))) do
    local name = p:match("([%w_]+/[%w_]+)%.lean$")
    if p:sub(#PROOFS + 1):find("/", 1, true) and (read(ROOT .. "/" .. p) or ""):find(HOLE, 1, true) then out[#out + 1] = name end
  end
  return out
end

local function claims()
  local by, seen = {}, {}
  local function add(text, where)
    local c = parse(text)
    if not c then print("note: skipped a malformed claim in " .. where); return end
    local id = table.concat({ c.lemma, c.tool or "", c.model or "", c.expires }, "|")
    if seen[id] then return end
    seen[id], c.where = true, where
    by[c.lemma] = by[c.lemma] or {}
    table.insert(by[c.lemma], c)
  end
  for p in lines((run("find " .. CLAIMS .. " -name '*.json'"))) do add(read(ROOT .. "/" .. p), "this checkout") end
  for ref in lines((git("for-each-ref --format='%(refname:short)' refs/remotes/origin/work"))) do
    for p in lines((git("ls-tree -r --name-only " .. q(ref) .. " -- " .. CLAIMS))) do
      if p:match("%.json$") then add((git("show " .. q(ref .. ":" .. p))), ref) end
    end
  end
  return by
end

local function list_command()
  local open, by, now = open_lemmas(), claims(), stamp()
  local free = 0
  for _, name in ipairs(open) do
    local said = {}
    local taken = false
    for _, c in ipairs(by[name] or {}) do
      taken = taken or live(c, now)
      said[#said + 1] = ("%s until %s: arm %s, %s, %s (%s)"):format(live(c, now) and "claimed" or "expired", c.expires, c.arm or "?", c.tool or "?", c.model or "?", c.where)
    end
    if not taken then free = free + 1 end
    print(("%-7s %s%s"):format(taken and "taken" or "free", name, #said > 0 and "\n          " .. table.concat(said, "\n          ") or ""))
  end
  print(("%d open lemmas, %d free"):format(#open, free))
end

local function claim_command(name, arm, tool, model)
  if not (name and arm and tool and model) then die("usage: claims.lua claim <Problem/Lemma> <A|B|C> <tool> <model>") end
  if not arm:match("^[ABC]$") then die("the arm is A, B or C") end
  if not (plain(tool) and plain(model)) then die("the tool and the model may not hold quotes or backslashes") end
  local open = false
  for _, n in ipairs(open_lemmas()) do open = open or n == name end
  if not open then die(name .. " is not an open lemma") end
  for _, c in ipairs(claims()[name] or {}) do
    if live(c, stamp()) and not (c.tool == tool and c.model == model) then die(name .. " is claimed until " .. c.expires .. " by " .. (c.tool or "?")) end
  end
  local p = CLAIMS .. name:gsub("/", "__") .. ".json"
  local f = assert(io.open(ROOT .. "/" .. p, "w"))
  f:write(('{"lemma": "%s", "arm": "%s", "tool": "%s", "model": "%s", "claimed": "%s", "expires": "%s"}\n')
    :format(name, arm, tool, model, stamp(), stamp(os.time() + HOURS * 3600)))
  f:close()
  print("wrote " .. p .. "; commit and push it now, so others can see it")
end

-- The answer for a replay worker, or nil and why not. `base` holds the locked statement and one `sorry`.
local function answer(base, new)
  local at = base:find(HOLE, 1, true)
  if not at then return nil, "it is not open on dev" end
  if new == base then return nil, "unchanged" end
  local statement = base:sub(1, at - 1):match(".*\n(theorem .*)$")
  if not statement or not new:find("\n" .. statement .. ":=", 1, true) then return nil, "the statement differs" end
  if not new:find("%f[%w_]sorry%f[^%w_]") then return nil, "it has no gaps: a complete proof goes through check_proofs.lua" end
  if new:find("```", 1, true) then return nil, "it holds a code fence" end
  return "```lean\n" .. new:gsub("%s+$", "") .. "\n```\n"
end

local function import_command(branch, worker, folder)
  if not (branch and worker and folder) then die("usage: claims.lua import <branch> <worker> <folder>") end
  if not worker:match("^[%w_-]+$") then die("a worker's name holds only letters, digits, - and _") end
  local _, known = git("rev-parse --verify --quiet " .. q(branch .. "^{commit}"))
  if not known then die("no such branch: " .. branch) end
  local base, ok = git("merge-base origin/dev " .. q(branch)); base = base:gsub("%s+$", "")
  if not ok then die(branch .. " shares no history with origin/dev") end
  local n = 0
  for p in lines((git("diff --name-only --diff-filter=M " .. base .. " " .. q(branch) .. " -- " .. PROOFS))) do
    local problem, lemma = p:match("^" .. PROOFS:gsub("%p", "%%%0") .. "([%w_]+)/([%w_]+)%.lean$")
    if problem then
      -- Against today's dev, not the fork point: a lemma proved since then needs no outline.
      local text, why = answer((git("show " .. q("origin/dev:" .. p))), (git("show " .. q(branch .. ":" .. p))))
      if text then
        local dir, try = folder .. "/" .. worker, 1
        run("mkdir -p " .. q(dir))
        local full = (dir:sub(1, 1) == "/" and "" or ROOT .. "/") .. dir .. "/" .. problem .. "__" .. lemma .. "."
        while read(full .. try .. ".txt") do try = try + 1 end
        local f = assert(io.open(full .. try .. ".txt", "w")); f:write(text); f:close()
        n = n + 1
        print("outline  " .. problem .. "/" .. lemma .. " as try " .. try)
      else print("skipped  " .. problem .. "/" .. lemma .. ": " .. why) end
    end
  end
  print(n .. " outlines imported")
end

local function self_test()
  local bad = 0
  local function check(what, ok) print((ok and "ok    " or "WRONG ") .. what); if not ok then bad = bad + 1 end end
  local c = parse('{"lemma": "Erdos835Known/Relabel", "arm": "A", "tool": "x", "model": "y", "claimed": "2026-12-21T10:00Z", "expires": "2026-12-21T12:00Z"}')
  check("a claim is read", c and c.lemma == "Erdos835Known/Relabel" and c.arm == "A")
  check("a claim without a lemma or an end is refused", not parse('{"arm": "A"}') and not parse('{"lemma": "A/B"}'))
  check("a claim ends on time", live(c, "2026-12-21T11:59Z") and not live(c, "2026-12-21T12:00Z"))
  check("times with seconds compare too", live({ expires = "2026-12-21T12:00:30Z" }, "2026-12-21T11:59Z"))
  local base = "import Mathlib\n\ntheorem t (n : ℕ) :\n    n = n " .. HOLE
  local function with(s) return (base:gsub(":= by\n  sorry\n", function() return s end)) end
  check("an outline with a gap is taken", answer(base, with(":= by\n  have h : True := by sorry\n  rfl\n")) ~= nil)
  check("helpers before the theorem are kept", (answer(base, with(":= by\n  exact h sorry\n"):gsub("\ntheorem", "\nlemma h : True := trivial\n\ntheorem", 1)) or ""):find("lemma h", 1, true) ~= nil)
  check("a complete proof is not an outline", answer(base, with(":= by\n  rfl\n")) == nil)
  check("a changed statement is refused", answer(base, (with(":= by\n  exact id sorry\n"):gsub("n = n", "0 = 0"))) == nil)
  check("an unchanged file is skipped", answer(base, base) == nil)
  check("a lemma closed on dev is skipped", answer(with(":= by\n  rfl\n"), base) == nil)
  if bad > 0 then die(bad .. " checks failed") end
end

local commands = { claim = claim_command, import = import_command, ["self-test"] = self_test }
if arg[1] and not commands[arg[1]] then die("unknown command " .. arg[1]) end
(commands[arg[1]] or list_command)(table.unpack(arg, 2))
