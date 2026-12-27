#!/usr/bin/env lua
-- Decides which problems are proved, and writes lean/check-report.json.
--
--   lua scripts/check_proofs.lua            check every problem that has a "module"
--   lua scripts/check_proofs.lua --changed  the same, but keep the last "kernel-checked" of a problem when nothing
--                                           it depends on has changed; for work in progress, not for a release
--   lua scripts/check_proofs.lua --fast     for daily work: replays with lean/ReplayOnce.lean, keeps what has not changed,
--                                           and writes lean/.lake/replay/fast-report.tsv, never the committed report
--   lua scripts/check_proofs.lua --cheats   check that false proofs are rejected; with --fast, by the fast replay
--   lua scripts/check_proofs.lua --lock     record the hashes of the trusted files
--
-- A problem is "kernel-checked" when its trusted files match lean/statements.lock, its proof has
-- the trusted statement and only the standard axioms (lean/CheckProof.lean), and leanchecker
-- replays every untrusted module it uses. Needs lake, jq and sha256sum.
--
-- "replayed" is the verdict of --fast: the same questions by lean/CheckStatements.lean, and a replay by the same kernel function on
-- one loaded Mathlib, with a receipt that lean/CheckReceipts.lean compares with the compiled files. It is a very good
-- prediction and is never "proved". Every full run makes the fast checks too, and fails when they disagree.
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
-- Lake repeats one harmless warning ("imports `Mathlib` ... designed for use with the module system") along every
-- import path. That was 1.4 million lines, 250 MB, and it filled the /tmp of a forge (2026-12-27). Only that line is left out,
-- while it is written; every other line stays, and the exit code is that of the command, not of the filter.
local NOISE = "^warning: .*: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; "
  .. "consider adding `module` to the start of this file$"
local stamps = {}
local function lean(cmd, name, attrs)
  local tmp = os.tmpname()
  stamps[#stamps + 1] = { tmp = tmp, name = name, attrs = attrs }
  local t = q(tmp)
  return ("( n=0; while :; do s=$(date +%%s%%N); { { %s; } 2>&1; echo $? >%s.rc; } | grep -v -e %s >%s.out; "
    .. "rc=$(cat %s.rc); rc=${rc:-1}; e=$(date +%%s%%N); "
    .. "if [ $rc = 69 ] && [ $n -lt 20 ] && grep -q runtime_busy %s.out; then n=$((n+1)); sleep 15; else break; fi; done; "
    .. "echo $s $e $rc $n >%s; cat %s.out; rm -f %s.out %s.rc; exit $rc )"):format(cmd, t, q(NOISE), t, t, t, t, t, t, t)
end
-- True when the output says that Lean did not run at all (the host refused or could not start it): no verdict.
local function not_run(out)
  out = out or ""
  return out:find("runtime_busy", 1, true) ~= nil or out:find("runtime_unavailable", 1, true) ~= nil
    or out:find("refused:lean:", 1, true) ~= nil or out:find("host-toolchain-unavailable", 1, true) ~= nil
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

-- The fast replay of {stmt, proof} items: one call for all, then its receipt is compared with the compiled files.
-- Returns, by proof: ok (true, false, or nil when it did not finish), detail, and the modules behind it.
local REPLAY = ".lake/replay"
local function receipt_check(receipt, items, name)
  local args = {}
  for i, it in ipairs(items) do args[i] = q(it.proof .. "=" .. it.stmt) end
  local _, out = finish(start(lean("lake env lean --run CheckReceipts.lean " .. q(receipt) .. " " .. table.concat(args, " "),
    name, { ["check.proofs"] = #items })))
  flush()
  local res = {}
  for proof, state, modules, reason in ("\n" .. out):gmatch("\n([^\t\n]+)\t([^\t\n]+)\t([^\t\n]*)\t([^\n]*)") do
    res[proof] = { complete = state == "complete", modules = modules, reason = reason }
  end
  return res, out
end
local function fast_replay(items, name)
  local res = {}
  if #items == 0 then return res end
  capture("mkdir -p " .. REPLAY)
  local receipt, args = REPLAY .. "/receipt-" .. name .. ".tsv", {}
  os.remove(LEAN .. "/" .. receipt) -- an old receipt must not speak for this run
  for i, it in ipairs(items) do args[i] = q(it.proof) end
  local _, out = finish(start(lean("lake env lean --run ReplayOnce.lean " .. q(receipt) .. " " .. table.concat(args, " "),
    "check.fast_replay", { ["check.proofs"] = #items })))
  flush()
  local ok = {}
  for proof, state, reason in ("\n" .. out):gmatch("\n([^\t\n]+)\t([^\t\n]+)\t%d+\t%d+\t([^\n]*)") do
    if state == "ok" then ok[#ok + 1] = { proof = proof } else res[proof] = { ok = false, detail = reason .. "\n" } end
  end
  for _, it in ipairs(items) do
    for _, o in ipairs(ok) do if o.proof == it.proof then o.stmt = it.stmt end end
    res[it.proof] = res[it.proof] or { detail = out }
  end
  if #ok > 0 then
    local complete, text = receipt_check(receipt, ok, "check.receipt")
    for _, o in ipairs(ok) do
      local c = complete[o.proof]
      if not c then res[o.proof] = { detail = text }
      else res[o.proof] = { ok = c.complete, detail = "receipt: " .. c.reason .. "\n", modules = c.modules, receipt = not c.complete } end
    end
  end
  return res, receipt
end

-- The statement and axiom check of all items in one call (lean/CheckStatements.lean). Returns the answers by proof; a
-- proof without an answer is missing, never passed.
local function fast_statements(items)
  local args = {}
  for i, it in ipairs(items) do args[i] = q(it.decl .. "=" .. it.stmt .. "=" .. it.proof) end
  local ok, out = finish(start(lean("lake env lean --run CheckStatements.lean " .. table.concat(args, " "),
    "check.fast_statement", { ["check.proofs"] = #items })))
  flush()
  local res = {}
  if not ok then return res, out end
  for proof, level, axioms, modules, reason in ("\n" .. out):gmatch("\n([^\t\n]+)\t([^\t\n]+)\t([^\t\n]*)\t([^\t\n]*)\t([^\n]*)") do
    res[proof] = { level = level, axioms = axioms, modules = modules, reason = reason }
  end
  return res, out
end
local function sorted(commas)
  local t = {}
  for x in commas:gmatch("[^,]+") do t[#t + 1] = x end
  table.sort(t)
  return table.concat(t, ",")
end
-- Compares them with what CheckProof.lean said: level, axioms, modules and reason.
local function statement_differences(judged, res)
  local differ = {}
  for proof, a in pairs(judged) do
    local b = res[proof]
    local function line(x) return table.concat({ x.level, sorted(x.axioms), sorted(x.modules), x.reason }, " | ") end
    if not b then differ[#differ + 1] = proof .. ": the fast statement check gave no answer"
    elseif line(a) ~= line(b) then
      differ[#differ + 1] = proof .. ": CheckProof says " .. line(a) .. ", CheckStatements says " .. line(b)
    end
  end
  table.sort(differ)
  return differ
end

-- Compares the verdicts of leanchecker with those of the fast replay. A replay that did not finish is not compared.
local function differences(items, res)
  local compared, differ = 0, {}
  for _, it in ipairs(items) do
    local r = res[it.proof]
    if it.level ~= "unfinished" and r.ok ~= nil then
      compared = compared + 1
      if r.ok ~= (it.level == "kernel-checked") then
        differ[#differ + 1] = it.proof .. ": leanchecker says " .. it.level .. ", the fast replay says "
          .. (r.ok and "ok" or "rejected: " .. r.detail)
      end
    end
  end
  return compared, differ
end

-- Checks {decl, stmt, proof} items; fills level, axioms, reason. With `fast` the replay is the fast one and a pass is
-- "replayed". Without it leanchecker decides, the fast replay runs too, and the disagreements are returned.
local function check(items, fast, name)
  local replay, judged = {}, {}
  local function take(it, a)
    it.level, it.axioms, it.reason = a.level, a.axioms, a.reason
    if it.level == "ok" then
      it.replay = {}
      for m in a.modules:gmatch("[^,]+") do it.replay[#it.replay + 1] = q(m) end
      replay[#replay + 1] = it
    end
  end
  if fast and #items > 0 then
    local res, text = fast_statements(items)
    for _, it in ipairs(items) do
      if not res[it.proof] then die("the statement check failed on " .. it.proof .. ":\n" .. text) end
      take(it, res[it.proof])
    end
  end
  each(fast and {} or items, function(it)
    return lean(table.concat({ "lake env lean --run CheckProof.lean", q(it.decl), q(it.stmt), q(it.proof) }, " "),
      "check.statement", { ["check.module"] = it.proof })
  end, function(it, ok, out)
    local a = {}
    a.level, a.axioms, a.modules, a.reason = out:match("^([^\t\n]*)\t([^\t\n]*)\t([^\t\n]*)\t([^\n]*)\n$")
    if not ok or not a.level then die("the checker failed on " .. it.proof .. ":\n" .. out) end
    judged[it.proof] = a
    take(it, a)
  end)
  lap("statements and axioms of " .. #items)
  if fast then
    local res, receipt = fast_replay(replay, name)
    for _, it in ipairs(replay) do
      local r = res[it.proof]
      it.modules = r.modules
      if r.ok then it.level = "replayed"
      elseif r.ok == nil then it.level, it.reason, it.detail = "unfinished", "the fast replay did not finish", r.detail
      elseif r.receipt then it.level, it.reason, it.detail = "rejected", "the receipt of the replay is incomplete", r.detail
      else it.level, it.reason, it.detail = "rejected", "the kernel replay failed", r.detail end
    end
    lap("fast replay of " .. #replay)
    return {}, receipt
  end
  each(replay, function(it)
    -- leanchecker also replays every module whose name starts with a given one, all at once, and each
    -- replay loads Mathlib. One thread makes it replay them in turn, so memory stays that of one replay.
    return lean("lake env env LEAN_NUM_THREADS=1 leanchecker " .. table.concat(it.replay, " "),
      "check.replay", { ["check.module"] = it.proof, ["check.replayed_modules"] = #it.replay })
  end, function(it, ok, out, stopped)
    if ok then
      it.level = "kernel-checked"
    elseif not_run(out) then
      -- Not a verdict either: Lean never ran on this host (no memory, or no toolchain container). Counting this as a
      -- rejection made the release gate of 2026-12-24 report two kernel-checked proofs as rejected.
      it.level, it.reason, it.detail = "unfinished", "Lean could not run on this host, so there is no verdict", out
    elseif stopped then
      -- Not a verdict on the proof: the replay was stopped before it finished.
      it.level, it.reason, it.detail = "unfinished", "the kernel replay was stopped before it finished, often for lack of memory", out
    else
      it.level, it.reason, it.detail = "rejected", "the kernel replay failed", out
    end
  end)
  lap("kernel replay of " .. #replay)
  local compared, differ = differences(replay, (fast_replay(replay, name)))
  local other = next(judged) and statement_differences(judged, (fast_statements(items))) or {}
  lap("fast checks of " .. #items .. ", for comparison")
  io.stderr:write(("fast statement check and CheckProof: %d compared, %d disagree\n"):format(#items, #other))
  io.stderr:write(("fast replay and leanchecker: %d compared, %d disagree, %d not compared\n"):format(compared, #differ, #replay - compared))
  local t = capture("date +%s%N"):match("%d+")
  span("check.compare", hex(8), root_id, t, t, { ["compare.count"] = compared, ["compare.disagree"] = #differ + #other,
    ["compare.missing"] = #replay - compared, ["compare.statements"] = #items })
  return table.move(other, 1, #other, #differ + 1, differ)
end
local function die_if_differ(differ)
  if #differ > 0 then
    die("the fast checks and the trusted ones DISAGREE. Release nothing until this is understood.\n" .. table.concat(differ, "\n"))
  end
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

-- Fingerprints for --fast. A stored "replayed" is used again only if every compiled file of ours behind the proof and its
-- statement has the same hash (imports are part of a compiled file, so the list of files cannot have changed either), and
-- the tools and pinned versions are the same. A pass only; anything missing, odd or cut off means: check again.
-- Mathlib's own files are not hashed: lean-toolchain and lake-manifest.json stand for them.
local FAST_TOOLS = { "lean-toolchain", "lake-manifest.json", "lakefile.toml", "CheckProof.lean", "CheckStatements.lean",
  "ReplayOnce.lean", "CheckReceipts.lean", "../scripts/check_proofs.lua" }
local OLEANS = ".lake/build/lib/lean/"
local function compiled() return hashes(list("find " .. OLEANS .. "LeanBoard -name '*.olean' | LC_ALL=C sort")) end
local function olean(module) return OLEANS .. module:gsub("%.", "/") .. ".olean" end
local function tools_line(it, inputs)
  local t = { "tools", it.decl, it.stmt, it.proof }
  for _, p in ipairs(FAST_TOOLS) do
    if not inputs[p] then return nil end
    t[#t + 1] = inputs[p]
  end
  return table.concat(t, " ")
end
local function fingerprint(it, axioms, modules, inputs, files)
  local tools = tools_line(it, inputs)
  if not tools then return nil end
  local lines, has = { tools, "axioms " .. axioms }, {}
  for m in modules:gmatch("[^,]+") do
    if not files[olean(m)] then return nil end
    lines[#lines + 1], has[m] = "file " .. m .. " " .. files[olean(m)], true
  end
  if not (has[it.stmt] and has[it.proof]) then return nil end
  lines[#lines + 1] = "end"
  return table.concat(lines, "\n") .. "\n"
end
-- The axioms of a stored verdict that still holds, or nil.
local function recall(text, it, inputs, files)
  local axioms = text:match("^tools [^\n]+\naxioms ([^\n]*)\n")
  if not axioms then return nil end
  local modules = {}
  for m in text:gmatch("\nfile (%S+) %x+") do modules[#modules + 1] = m end
  if fingerprint(it, axioms, table.concat(modules, ","), inputs, files) == text then return axioms end
end
local function fingerprint_file(it) return LEAN .. "/" .. REPLAY .. "/verdict-" .. it.proof:gsub("[^%w%.]", "_") .. ".txt" end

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

local function problems_command(changed_only, fast)
  local wrong = lock_mismatch(read_lock(), hashes(trusted_files()))
  if wrong then
    die(wrong .. " does not match lean/statements.lock. If the statement was meant to change, "
      .. "review it and run: lua scripts/check_proofs.lua --lock")
  end
  local input_files = list("{ printf '%s\\n' lean-toolchain lake-manifest.json lakefile.toml "
    .. "CheckProof.lean " .. (fast and "CheckStatements.lean ReplayOnce.lean CheckReceipts.lean " or "") .. "statements.lock LeanBoard.lean ../scripts/check_proofs.lua; "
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
  local files, todo = fast and compiled(), items
  if fast then
    todo = {}
    for _, it in ipairs(items) do
      local f = io.open(fingerprint_file(it))
      local axioms = f and recall(f:read("a"), it, inputs, files)
      if f then f:close() end
      if axioms then it.level, it.axioms, it.reason, it.kept = "replayed", axioms, "", true else todo[#todo + 1] = it end
    end
    check(todo, true, "fast")
  else
    die_if_differ(check(changed_only and keep_unchanged(items, inputs) or items, false, "full"))
  end

  -- A file edited while the check ran would otherwise be recorded as checked.
  local after = hashes(input_files)
  for _, p in ipairs(input_files) do
    if after[p] ~= inputs[p] then die(p .. " changed during the check; run it again") end
  end
  if fast then
    local now, out, open = compiled(), {}, 0
    for p, sha in pairs(files) do if now[p] ~= sha then die(p .. " changed during the check; run it again") end end
    for _, it in ipairs(todo) do
      local text = it.level == "replayed" and it.modules and fingerprint(it, it.axioms, it.modules, inputs, files)
      if text then
        local path = fingerprint_file(it)
        write(path .. ".new", text); os.rename(path .. ".new", path)
      end
    end
    for i, it in ipairs(items) do
      out[i] = table.concat({ it.id, it.level, it.axioms, it.reason }, "\t") .. "\n"
      print(it.id .. ": " .. it.level .. (it.kept and " (unchanged since the last fast check)" or "") .. (it.reason ~= "" and " (" .. it.reason .. ")" or ""))
      if it.detail then io.stderr:write(it.detail) end
      if it.level ~= "replayed" then open = open + 1 end
    end
    capture("mkdir -p " .. REPLAY)
    write(LEAN .. "/" .. REPLAY .. "/fast-report.tsv", table.concat(out))
    print(("%d of %d replayed, %d checked now. Not proved: that needs the full check."):format(#items - open, #items, #todo))
    if open > 0 then die(open .. " problems were not replayed") end
    return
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
  SameName = { "rejected", "kernel replay failed" },
  SkipKernel = { "rejected", "kernel replay failed" },
  Sorry = { "has-sorry", "" },
  UserAxiom = { "extra-axioms", "Cheats.cheat" },
  WeakerConclusion = { "rejected", "statement differs" },
}

-- A receipt that lies must be refused: one line dropped, one marked as skipped, one of another content.
local function receipt_tests(receipt, items, report)
  local good = {}
  for _, it in ipairs(items) do if it.level == "replayed" then good[#good + 1] = it end end
  local it = good[1]
  local f = assert(io.open(LEAN .. "/" .. receipt))
  local lines = {}
  for l in f:lines() do if l:match("^[^\t]*") == it.proof then lines[#lines + 1] = l end end
  f:close()
  local bad, last = receipt .. ".changed", #lines
  local function try(change)
    local copy = table.move(lines, 1, last, 1, {})
    change(copy)
    write(LEAN .. "/" .. bad, table.concat(copy, "\n") .. "\n")
    local r = receipt_check(bad, { it }, "check.receipt_test")[it.proof]
    os.remove(LEAN .. "/" .. bad)
    return r and r.complete
  end
  report("receipt, as written", try(function() end) == true, "accepted")
  report("receipt, dropped declaration", try(function(c) c[last] = nil end) == false, "refused")
  report("receipt, false skip", try(function(c) c[last] = c[last]:gsub("accepted$", "skipped:unsafe") end) == false, "refused")
  report("receipt, other content", try(function(c) c[last] = c[last]:gsub("\t%d+\taccepted$", "\t1\taccepted") end) == false, "refused")
end
local function fingerprint_tests(report)
  local it = { decl = "d", stmt = "A.S", proof = "A.P" }
  local inputs, files = {}, { [olean("A.S")] = "aa", [olean("A.P")] = "bb", [olean("A.Q")] = "cc" }
  for i, p in ipairs(FAST_TOOLS) do inputs[p] = "0" .. i end
  local text = fingerprint(it, "propext", "A.S,A.P,A.Q", inputs, files)
  local function with(t, k, v) local c = {}; for a, b in pairs(t) do c[a] = b end; c[k] = v; return c end
  report("fingerprint, unchanged", recall(text, it, inputs, files) == "propext", "kept")
  report("fingerprint, import rebuilt", not recall(text, it, inputs, with(files, olean("A.Q"), "dd")), "checked again")
  report("fingerprint, import gone", not recall(text, it, inputs, with(files, olean("A.Q"), nil)), "checked again")
  for _, p in ipairs(FAST_TOOLS) do
    report("fingerprint, " .. p, not recall(text, it, with(inputs, p, "ff"), files), "checked again")
  end
  report("fingerprint, other theorem", not recall(text, with(it, "decl", "e"), inputs, files), "checked again")
  report("fingerprint, cut off", not recall(text:sub(1, -5), it, inputs, files), "checked again")
  report("fingerprint, proof not listed", fingerprint(it, "", "A.S,A.Q", inputs, files) == nil, "not stored")
end

local function cheats_command(fast)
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
  local differ, receipt = check(items, fast, "cheats")
  local bad = 0
  local function report(name, ok, got)
    print((ok and "ok    " or "WRONG ") .. name .. ": " .. got)
    if not ok then bad = bad + 1 end
  end
  for _, it in ipairs(items) do
    local want = EXPECT[it.name]
    if fast and want[1] == "kernel-checked" then want = { "replayed", want[2] } end
    report(it.name, it.level == want[1] and it.reason:find(want[2], 1, true) ~= nil,
      it.level .. (it.reason ~= "" and " (" .. it.reason .. ")" or ""))
  end
  local a, b = { x = "1" }, { x = "1", y = "2" }
  report("lock, unchanged", lock_mismatch(a, a) == nil, "accepted")
  report("lock, edited file", lock_mismatch(a, { x = "9" }) == "x", "refused")
  report("lock, unlisted file", lock_mismatch(a, b) == "y", "refused")
  report("lock, missing file", lock_mismatch(b, a) == "y", "refused")
  local a1, a2, a3 = { proof = "p", level = "kernel-checked" }, { proof = "p", level = "rejected" }, { proof = "p", level = "unfinished" }
  local function differ_of(it, r) local n, d = differences({ it }, { p = r }); return n .. "/" .. #d end
  report("agreement", differ_of(a1, { ok = true }) == "1/0" and differ_of(a2, { ok = false, detail = "" }) == "1/0", "not reported")
  report("disagreement", differ_of(a1, { ok = false, detail = "" }) == "1/1" and differ_of(a2, { ok = true }) == "1/1", "reported")
  local s1 = { level = "ok", axioms = "a,b", modules = "M", reason = "" }
  local function s_of(b) return #statement_differences({ p = s1 }, { p = b }) end
  report("statements, same", s_of({ level = "ok", axioms = "b,a", modules = "M", reason = "" }) == 0, "not reported")
  report("statements, other axioms", s_of({ level = "ok", axioms = "a", modules = "M", reason = "" }) == 1, "reported")
  report("statements, other modules", s_of({ level = "ok", axioms = "a,b", modules = "", reason = "" }) == 1, "reported")
  report("statements, no answer", s_of(nil) == 1, "reported")
  report("unfinished replay", differ_of(a3, { ok = true }) == "0/0" and differ_of(a1, {}) == "0/0", "not compared")
  if fast then
    receipt_tests(receipt, items, report)
    fingerprint_tests(report)
  end
  if bad > 0 then die(bad .. " wrong verdicts") end
  die_if_differ(differ)
  print("All verdicts correct.")
end

local mode, fast = nil, false
for _, a in ipairs(arg) do
  if a == "--fast" and not fast then fast = true
  elseif not mode and (a == "--cheats" or a == "--changed" or a == "--lock") then mode = a
  else die("unknown option " .. a) end
end
if fast and mode and mode ~= "--cheats" then die("--fast goes alone or with --cheats") end
local function now() local p = io.popen("date +%s%N"); local t = p:read("l"); p:close(); return t end
local began = now()
if mode == "--cheats" then cheats_command(fast)
elseif mode == "--lock" then lock_command()
else problems_command(mode == "--changed", fast) end
span("check.run", root_id, nil, began, now(), { ["check.mode"] = (fast and "fast " or "") .. (mode or (fast and "" or "full")):gsub("^%-+", ""),
  ["check.parallel"] = PARALLEL })
