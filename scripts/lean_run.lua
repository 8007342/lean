-- Runs Lean on one file and separates "Lean rejected the proof" from "this computer could not check it".
--   run(cmd)  runs a shell command in the repository and returns its output and exit code
--   prefix    goes before `timeout`, for example a lock; "" for none
-- Returns the output and the exit code of a check that really took place, or nil when none could.
-- `info.slow` is true when Lean ran out of time on a healthy computer: then the proof itself is too slow.
local PROBE = "import Mathlib\nexample : 1 + 1 = 2 := by norm_num\n"
local function not_started(out, rc)
  return rc == 69 or out:find("refused:lean:", 1, true) ~= nil or out:find("runtime_unavailable", 1, true) ~= nil
end
-- The time limit has to be inside the Lean container: from outside, `timeout` stops only the front command, Lean
-- keeps running and its helper keeps our pipe open for ever. The outer limit is for a container that never starts;
-- its output goes to a file, so that a helper left behind cannot hold us up.
local function command(file, limit, prefix)
  local out = ".lake/tmp-probe/" .. file:gsub("[^%w]", "_") .. ".out"
  return "mkdir -p lean/.lake/tmp-probe && cd lean && " .. prefix .. " timeout " .. (limit + 120) .. " lake env timeout -k 5 " .. limit
    .. " lean '" .. file .. "' > '" .. out .. "' 2>&1 < /dev/null; r=$?; cat '" .. out .. "'; (exit $r)"
end
local function check(run, file, limit, prefix, info)
  info = info or {}
  local timeouts = 0
  for try = 1, 8 do
    local out, rc = run(command(file, limit, prefix))
    if not_started(out, rc) then
      print("Lean did not start, try " .. try); run("sleep " .. 10 * math.min(try, 6))
    elseif rc == 124 or rc == 137 then
      timeouts = timeouts + 1
      -- A small proof that always works, and takes about 4 s here, tells whether the computer is to blame.
      run("mkdir -p lean/.lake/tmp-probe; printf '%s' '" .. PROBE .. "' > lean/.lake/tmp-probe/probe.lean")
      local _, healthy = run(command(".lake/tmp-probe/probe.lean", 30, ""))
      if healthy == 0 and timeouts >= 2 then
        info.slow = true
        return "error: Lean ran out of time (" .. limit .. " s). Use a faster proof: smaller steps, less search.\n", 1
      end
      print("Lean ran out of time, " .. (healthy == 0 and "checking again" or "and this computer is slow right now")); if healthy ~= 0 then run("sleep 60") end
    elseif rc == 0 or rc == 1 then return out, rc
    else print("Lean stopped with code " .. tostring(rc) .. ", try " .. try); run("sleep 10") end
  end
  return nil
end
return { check = check, not_started = not_started }
