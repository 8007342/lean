#!/usr/bin/env lua
-- Decides which problems are proved, and writes lean/check-report.json.
--
--   lua scripts/check_proofs.lua            check every problem that has a "module"
--   lua scripts/check_proofs.lua --changed  the same, but keep the last "kernel-checked" of a problem when nothing
--                                           it depends on has changed; for work in progress, not for a release
--   lua scripts/check_proofs.lua --cheats   check that false proofs are rejected
--   lua scripts/check_proofs.lua --lock     record the hashes of the trusted files
--
-- A problem is "kernel-checked" when its trusted files match lean/statements.lock, its proof has
-- the trusted statement and only the standard axioms (lean/CheckProof.lean), and leanchecker
-- replays every untrusted module it uses. Needs lake, jq and sha256sum.
--
-- Not covered: building a proof runs its code unsandboxed. This catches careless or over-eager
-- proofs, not a file written to attack the checker.

local ROOT = arg[0]:match("^(.*)/scripts/[^/]+$") or "."
local LEAN = ROOT .. "/lean"
-- How many checks run at once; each loads Mathlib. A smaller computer can set CHECK_PARALLEL=1.
local PARALLEL = math.max(1, math.floor(tonumber(os.getenv("CHECK_PARALLEL") or "4") or 4))

local function q(s) return "'" .. s:gsub("'", "'\\''") .. "'" end
local function die(msg) io.stderr:write("error: " .. msg .. "\n"); os.exit(1) end

local function start(cmd) return io.popen("cd " .. q(LEAN) .. " && " .. cmd, "r") end
-- Returns ok, the output, and whether the command was stopped from outside: by a signal, or with an exit code
-- above 128, which is how the shell reports a child killed, for example by the system when memory ran out.
local function finish(p)
  local out = p:read("a")
  local ok, how, code = p:close()
  return ok == true, out, how == "signal" or (how == "exit" and (code or 0) > 128)
end
local function capture(cmd)
  local ok, out = finish(start(cmd))
  if not ok then die("failed: " .. cmd .. "\n" .. out) end
  return out
end

-- Telemetry: one OpenTelemetry span per Lean call and per run, in the files of `lemma-finder serve`, so that one
-- report covers both. Counts, times and module names only. `CHECK_TRACE=0` turns it off. It never changes a verdict.
local TRACE = os.getenv("CHECK_TRACE") ~= "0" and ((os.getenv("HOME") or "") .. "/.cache/tillandsias-project/telemetry")
local function hex(n)
  local r = assert(io.open("/dev/urandom", "rb"))
  local b = r:read(n); r:close()
  return (b:gsub(".", function(c) return ("%02x"):format(c:byte()) end))
end
local trace_id, root_id = hex(16), hex(8)
local function span(name, id, parent, t0, t1, attrs)
  if not (TRACE and t0 and t1) then return end
  local as = {}
  for k, v in pairs(attrs) do
    as[#as + 1] = ('{"key":"%s","value":{"%s":"%s"}}'):format(k, math.type(v) == "integer" and "intValue" or "stringValue",
      (tostring(v):gsub('[^%w%._%-/ ]', "_")))
  end
  local f = io.open(("%s/spans-%d.jsonl"):format(TRACE, os.time() // 86400), "a")
  if not f then return end
  f:write(('{"resourceSpans":[{"resource":{"attributes":[{"key":"service.name","value":{"stringValue":"check-proofs"}}]},'
    .. '"scopeSpans":[{"scope":{"name":"check-proofs"},"spans":[{"traceId":"%s","spanId":"%s",%s"name":"%s","kind":1,'
    .. '"startTimeUnixNano":"%s","endTimeUnixNano":"%s","attributes":[%s]}]}]}]}\n')
    :format(trace_id, id, parent and ('"parentSpanId":"%s",'):format(parent) or "", name, t0, t1, table.concat(as, ",")))
  f:close()
end

-- Wraps a Lean command so that it notes its own start and end, and waits when the host has no memory for it just now
-- (exit 69, `runtime_busy`: nothing ran, so there is no verdict to lose). After about 5 minutes it gives up as before.
local stamps = {}
local function lean(cmd, name, attrs)
  local tmp = os.tmpname()
  stamps[#stamps + 1] = { tmp = tmp, name = name, attrs = attrs }
  local t = q(tmp)
  return ("( n=0; while :; do s=$(date +%%s%%N); %s >%s.out 2>&1; rc=$?; e=$(date +%%s%%N); "
    .. "if [ $rc = 69 ] && [ $n -lt 20 ] && grep -q runtime_busy %s.out; then n=$((n+1)); sleep 15; else break; fi; done; "
    .. "echo $s $e $rc $n >%s; cat %s.out; rm -f %s.out; exit $rc )"):format(cmd, t, t, t, t, t)
end
-- Writes the spans of the calls that have ended.
local function flush()
  for _, x in ipairs(stamps) do
    local f = io.open(x.tmp)
    local t0, t1, rc, n = (f and f:read("a") or ""):match("(%d+) (%d+) (%d+) (%d+)")
    if f then f:close() end
    os.remove(x.tmp)
    x.attrs["exit"], x.attrs["busy.retries"] = math.tointeger(rc or 0), math.tointeger(n or 0)
    span(x.name, hex(8), root_id, t0, t1, x.attrs)
  end
  stamps = {}
end

local function hashes(paths)
  local res = {}
  if #paths == 0 then return res end
  local quoted = {}
  for i, p in ipairs(paths) do quoted[i] = q(p) end
  for line in capture("sha256sum -- " .. table.concat(quoted, " ")):gmatch("[^\n]+") do
    local sha, path = line:match("^(%x+)%s+%*?(.+)$")
    res[path] = sha
  end
  return res
end

local function list(cmd)
  local res = {}
  for line in capture(cmd):gmatch("[^\n]+") do res[#res + 1] = line end
  return res
end

local function trusted_files()
  return list("find LeanBoard/Statements LeanBoard/Defs -name '*.lean' 2>/dev/null | LC_ALL=C sort")
end

local function read_lock()
  local res, f = {}, io.open(LEAN .. "/statements.lock")
  if not f then return res end
  for line in f:lines() do
    local sha, path = line:match("^(%x+)  (.+)$")
    if sha then res[path] = sha end
  end
  f:close()
  return res
end

-- Returns the first trusted file that is missing from the lock or differs from it.
local function lock_mismatch(lock, actual)
  for path, sha in pairs(actual) do
    if lock[path] ~= sha then return path end
  end
  for path in pairs(lock) do
    if not actual[path] then return path end
  end
end

-- Runs cmd(item) for every item, a few at a time (each loads Mathlib), then done(item, ok, output).
local function each(items, cmd, done)
  for first = 1, #items, PARALLEL do
    local running = {}
    for i = first, math.min(first + PARALLEL - 1, #items) do
      running[#running + 1] = { items[i], start(cmd(items[i])) }
    end
    local results = {}
    for j, r in ipairs(running) do results[j] = table.pack(finish(r[2])) end
    flush()
    for j, r in ipairs(running) do done(r[1], table.unpack(results[j], 1, 3)) end
  end
end

-- Wall time of a stage, in whole seconds, on stderr.
local clock = os.time()
local function lap(stage)
  local now = os.time()
  io.stderr:write(("time: %s %d s\n"):format(stage, now - clock))
  clock = now
end

-- Checks {decl, stmt, proof} items; fills level, axioms, reason.
local function check(items)
  local replay = {}
  each(items, function(it)
    return lean(table.concat({ "lake env lean --run CheckProof.lean", q(it.decl), q(it.stmt), q(it.proof) }, " "),
      "check.statement", { ["check.module"] = it.proof })
  end, function(it, ok, out)
    local modules
    it.level, it.axioms, modules, it.reason = out:match("^([^\t\n]*)\t([^\t\n]*)\t([^\t\n]*)\t([^\n]*)\n$")
    if not ok or not it.level then die("the checker failed on " .. it.proof .. ":\n" .. out) end
    if it.level == "ok" then
      it.replay = {}
      for m in modules:gmatch("[^,]+") do it.replay[#it.replay + 1] = q(m) end
      replay[#replay + 1] = it
    end
  end)
  lap("statements and axioms of " .. #items)
  each(replay, function(it)
    -- leanchecker also replays every module whose name starts with a given one, all at once, and each
    -- replay loads Mathlib. One thread makes it replay them in turn, so memory stays that of one replay.
    return lean("lake env env LEAN_NUM_THREADS=1 leanchecker " .. table.concat(it.replay, " "),
      "check.replay", { ["check.module"] = it.proof, ["check.replayed_modules"] = #it.replay })
  end, function(it, ok, out, stopped)
    if ok then
      it.level = "kernel-checked"
    elseif stopped then
      -- Not a verdict on the proof: the replay was stopped before it finished.
      it.level, it.reason, it.detail = "unfinished", "the kernel replay was stopped before it finished, often for lack of memory", out
    else
      it.level, it.reason, it.detail = "rejected", "the kernel replay failed", out
    end
  end)
  lap("kernel replay of " .. #replay)
end

-- For --changed. A verdict depends only on the tools below and on the files a problem uses, so an unchanged
-- "kernel-checked" can be kept. Any mention of a module counts as a use: too many files is safe, too few is not.
local TOOLS = { "lean-toolchain", "lake-manifest.json", "lakefile.toml", "CheckProof.lean", "../scripts/check_proofs.lua" }
local function files_used(roots, known)
  local seen, todo = {}, {}
  local function add(module)
    local path = module:gsub("%.", "/") .. ".lean"
    if known[path] and not seen[path] then seen[path] = true; todo[#todo + 1] = path end
  end
  for _, m in ipairs(roots) do add(m) end
  while #todo > 0 do
    local f = assert(io.open(LEAN .. "/" .. table.remove(todo)))
    for m in f:read("a"):gmatch("LeanBoard[%w_%.]*") do add((m:gsub("%.$", ""))) end
    f:close()
  end
  return seen
end
-- Fills level, axioms and reason from the last report where that is allowed; returns the items still to check.
local function keep_unchanged(items, inputs)
  local old, level, axioms = {}, {}, {}
  local report = io.open(LEAN .. "/check-report.json")
  if not report then return items end
  report:close()
  for _, line in ipairs(list([[jq -r '.inputs | to_entries[] | [.key, .value] | @tsv' check-report.json]])) do
    local path, sha = line:match("^([^\t]+)\t(%x+)$")
    if path then old[path] = sha end
  end
  for _, line in ipairs(list([[jq -r '.results | to_entries[] | [.key + "|" + .value.decl + "|" + .value.module, .value.level, (.value.axioms | join(","))] | @tsv' check-report.json]])) do
    local key, l, a = line:match("^([^\t]+)\t([^\t]+)\t([^\t]*)$")
    if key then level[key], axioms[key] = l, a end
  end
  for _, p in ipairs(TOOLS) do if not inputs[p] or old[p] ~= inputs[p] then return items end end
  local todo = {}
  for _, it in ipairs(items) do
    local key = it.id .. "|" .. it.decl .. "|" .. it.module
    local same = level[key] == "kernel-checked"
    local used = files_used({ it.stmt, it.proof }, inputs)
    if not next(used) then same = false end
    for path in pairs(used) do if old[path] ~= inputs[path] then same = false end end
    if same then
      it.level, it.axioms, it.reason, it.kept = "kernel-checked", axioms[key], "", true
    else
      todo[#todo + 1] = it
    end
  end
  return todo
end

local function json(s)
  return '"' .. s:gsub('[%c"\\]', function(c) return ("\\u%04x"):format(c:byte()) end) .. '"'
end

local function write(path, text)
  local f = assert(io.open(path, "w"))
  f:write(text)
  f:close()
end

local function lock_command()
  local files, out = trusted_files(), {}
  local sums = hashes(files)
  for _, p in ipairs(files) do out[#out + 1] = sums[p] .. "  " .. p .. "\n" end
  write(LEAN .. "/statements.lock", table.concat(out))
  print("locked " .. #files .. " trusted files")
end

local function problems_command(changed_only)
  local wrong = lock_mismatch(read_lock(), hashes(trusted_files()))
  if wrong then
    die(wrong .. " does not match lean/statements.lock. If the statement was meant to change, "
      .. "review it and run: lua scripts/check_proofs.lua --lock")
  end
  local input_files = list("{ printf '%s\\n' lean-toolchain lake-manifest.json lakefile.toml "
    .. "CheckProof.lean statements.lock LeanBoard.lean ../scripts/check_proofs.lua; "
    .. "find LeanBoard -name '*.lean'; } | LC_ALL=C sort")
  local inputs = hashes(input_files)
  capture(lean("lake build", "check.build", { ["check.module"] = "LeanBoard" }))
  flush()
  lap("build")

  local items = {}
  for _, line in ipairs(list([[jq -r '.problems[] | select(.module) | [.id, .decl, .module] | @tsv' problems.json]])) do
    local id, decl, module = line:match("^([^\t]+)\t([^\t]+)\t([^\t]+)$")
    if not id then die("a problem with a module also needs a decl: " .. line) end
    items[#items + 1] = { id = id, decl = decl, module = module,
      stmt = "LeanBoard.Statements." .. module, proof = "LeanBoard.Proofs." .. module }
  end
  check(changed_only and keep_unchanged(items, inputs) or items)

  -- A file edited while the check ran would otherwise be recorded as checked.
  local after = hashes(input_files)
  for _, p in ipairs(input_files) do
    if after[p] ~= inputs[p] then die(p .. " changed during the check; run it again") end
  end

  local ins, res = {}, {}
  for i, p in ipairs(input_files) do ins[i] = "    " .. json(p) .. ": " .. json(inputs[p]) end
  for i, it in ipairs(items) do
    local ax = {}
    for a in it.axioms:gmatch("[^,]+") do ax[#ax + 1] = a end
    table.sort(ax)
    for j, a in ipairs(ax) do ax[j] = json(a) end
    res[i] = ('    %s: {\n      "decl": %s,\n      "module": %s,\n      "level": %s,\n      "axioms": [%s],\n      "reason": %s\n    }')
      :format(json(it.id), json(it.decl), json(it.module), json(it.level), table.concat(ax, ", "), json(it.reason))
    print(it.id .. ": " .. it.level .. (it.kept and " (unchanged since the last check)" or "") .. (it.reason ~= "" and " (" .. it.reason .. ")" or ""))
    if it.detail then io.stderr:write(it.detail) end
  end
  local toolchain = capture("cat lean-toolchain"):gsub("%s+$", "")
  local mathlib = capture([[jq -r '.packages[] | select(.name == "mathlib") | .rev' lake-manifest.json]]):gsub("%s+$", "")
  write(LEAN .. "/check-report.json", ('{\n  "checkedAt": %s,\n  "method": "statement+axioms+leanchecker",\n'
    .. '  "toolchain": %s,\n  "mathlibRev": %s,\n  "inputs": {\n%s\n  },\n  "results": {\n%s\n  }\n}\n'):format(
    json(os.date("!%Y-%m-%dT%H:%M:%SZ")), json(toolchain), json(mathlib),
    table.concat(ins, ",\n"), table.concat(res, ",\n")))
  print("wrote lean/check-report.json")
end

-- The expected verdict is exact: a cheat that merely fails to build is not a pass.
local EXPECT = {
  ExtraHypothesis = { "rejected", "statement differs" },
  HiddenAxiom = { "extra-axioms", "Cheats.hidden" },
  HonestDefinition = { "kernel-checked", "" },
  HonestPigeonhole = { "kernel-checked", "" },
  OtherDefinition = { "rejected", "which the statement does not use" },
  NativeDecide = { "extra-axioms", "native_decide" },
  RedefinedNotion = { "rejected", "defined in Cheats.Proofs" },
  ShadowedName = { "rejected", "statement differs" },
  SkipKernel = { "rejected", "kernel replay failed" },
  Sorry = { "has-sorry", "" },
  UserAxiom = { "extra-axioms", "Cheats.cheat" },
  WeakerConclusion = { "rejected", "statement differs" },
}

local function cheats_command()
  capture(lean("lake build Cheats", "check.build", { ["check.module"] = "Cheats" }))
  flush()
  local items = {}
  for _, f in ipairs(list("ls Cheats/Statements")) do
    local name = f:match("^(.*)%.lean$")
    if not EXPECT[name] then die("no expected verdict for Cheats/Statements/" .. f) end
    items[#items + 1] = { name = name, decl = "Cheats.claim",
      stmt = "Cheats.Statements." .. name, proof = "Cheats.Proofs." .. name }
  end
  local expected = 0
  for _ in pairs(EXPECT) do expected = expected + 1 end
  if #items ~= expected then die("the suite has " .. #items .. " cases, expected " .. expected) end
  check(items)
  local bad = 0
  local function report(name, ok, got)
    print((ok and "ok    " or "WRONG ") .. name .. ": " .. got)
    if not ok then bad = bad + 1 end
  end
  for _, it in ipairs(items) do
    local want = EXPECT[it.name]
    report(it.name, it.level == want[1] and it.reason:find(want[2], 1, true) ~= nil,
      it.level .. (it.reason ~= "" and " (" .. it.reason .. ")" or ""))
  end
  local a, b = { x = "1" }, { x = "1", y = "2" }
  report("lock, unchanged", lock_mismatch(a, a) == nil, "accepted")
  report("lock, edited file", lock_mismatch(a, { x = "9" }) == "x", "refused")
  report("lock, unlisted file", lock_mismatch(a, b) == "y", "refused")
  report("lock, missing file", lock_mismatch(b, a) == "y", "refused")
  if bad > 0 then die(bad .. " wrong verdicts") end
  print("All verdicts correct.")
end

local commands = { ["--cheats"] = cheats_command, ["--changed"] = function() problems_command(true) end, ["--lock"] = lock_command }
if arg[1] and not commands[arg[1]] then die("unknown option " .. arg[1]) end
local function now() local p = io.popen("date +%s%N"); local t = p:read("l"); p:close(); return t end
local began = now()
;(commands[arg[1]] or problems_command)()
span("check.run", root_id, nil, began, now(), { ["check.mode"] = ((arg[1] or "full"):gsub("^%-+", "")), ["check.parallel"] = PARALLEL })
