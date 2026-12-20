#!/usr/bin/env lua
-- Runs the registered local-model comparison (lean/journal/local-models-1) without supervision.
--
--   lua scripts/local_compare.lua run [minutes]   continue where it stopped; 25 minutes by default
--   lua scripts/local_compare.lua report          pass@1, pass@2, pass@4, time and tokens per model
--
-- `run` is safe to stop and start again: finished attempts are kept. It uses no cloud model. It stops
-- if the lemma finder or the embedder is not working, because the rules say Local Experts are on.
-- The run with both provers together is separate: the host has to load both models first.
local ROOT = arg[0]:match("^(.*)/scripts/[^/]+$") or "."
local DIR = "lean/journal/local-models-1"
local URL = "http://inference:13305/api/v1"
local FINDER = os.getenv("LEMMA_FINDER") or ((os.getenv("CARGO_TARGET_DIR") or "target") .. "/release/lemma-finder")
local MODELS = { -- the order is by size, so that the quick ones report first
  "Goedel-Prover-V2-8B-Q4_K_M",
  "Ternary-Bonsai-2.5-27B-GGUF-Ternary-Bonsai-2.5-27B-Q2_0-mtp",
  "Goedel-Prover-V3-Q4_K_M",
  "Qwen3.6-35B-A3B-MTP-GGUF",
  "Qwen4-35B-A3B-GGUF",
}
local function q(s) return "'" .. s:gsub("'", "'\\''") .. "'" end
local function run(cmd)
  local p = io.popen("cd " .. q(ROOT) .. " && { " .. cmd .. "; }; echo \"rc=$?\""); local s = p:read("a"); p:close()
  local body, rc = s:match("^(.*)rc=(%d+)%s*$"); return body, tonumber(rc)
end
local conf = DIR .. "/run.json"
local function get(k) return (run("jq -r " .. q(k) .. " " .. conf):gsub("%s+$", "")) end
local SAMPLES, ROUNDS, LIMIT = tonumber(get(".samples")), tonumber(get(".rounds")), tonumber(get(".minutes_per_model"))
local lemmas = {}
for l in run("jq -r '.lemmas[]' " .. conf):gmatch("[^\n]+") do lemmas[#lemmas + 1] = l end
local function file(model) return DIR .. "/" .. model:gsub("[^%w%-]", "_") .. ".jsonl" end
local function spent(model) return tonumber((run("jq -s 'map(.seconds)|add // 0' " .. q(file(model)) .. " 2>/dev/null"))) or 0 end
local function count(model) return tonumber((run("grep -c . " .. q(file(model)) .. " 2>/dev/null"))) or 0 end

-- The rules allow only the model under test and the embedder on the GPU. Small helpers that run on the
-- CPU (-ngl 0) are fine. The speed is measured after the model is warm, with nothing else running.
local SLOW = { ["Qwen4-35B-A3B-GGUF"] = 5 } -- larger than the GPU, so part of it runs on the CPU
local function ready(model)
  local ask = function(n) return run("jq -n --arg m " .. q(model) .. " '{model:$m, max_tokens:" .. n
    .. ", temperature:0, messages:[{role:\"user\", content:\"Count upwards from 1, one number per line, without stopping.\"}]}'"
    .. " | curl -sS -m 600 " .. URL .. "/chat/completions -H 'content-type: application/json' -d @- | jq -r '.usage.completion_tokens // 0'") end
  -- A question to a model that is not loaded makes the server load it, with its own settings. So look first.
  local loaded = run("curl -sS -m 20 " .. URL .. "/health | jq -r '.all_models_loaded[]|select(.status==\"ready\")|.model_name'")
  if not ("\n" .. loaded):find("\n" .. model .. "\n", 1, true) then return nil, "it is not loaded; the host has to load it first" end
  ask(8)
  local others = run("curl -sS -m 20 " .. URL .. "/health | jq -r --arg m " .. q(model)
    .. " '.all_models_loaded[]|select(.type==\"llm\" and .model_name!=$m)|select((.launch_command|join(\" \")|test(\"-ngl 0( |$)\"))|not)|.model_name'")
  if others:match("%S") then return nil, "another large model is loaded: " .. others:gsub("%s+", " ") end
  local t0 = run("date +%s%N"); local n = tonumber((ask(400))) or 0; local t1 = run("date +%s%N")
  local speed = n / ((tonumber(t1) - tonumber(t0)) / 1e9)
  local f = assert(io.open(ROOT .. "/" .. DIR .. "/speeds.tsv", "a"))
  f:write(("%s\t%s\t%.1f tokens a second\n"):format(os.date("!%Y-%m-%dT%H:%M:%SZ"), model, speed)); f:close()
  print(("%s: %.1f tokens a second"):format(model, speed))
  if speed < (SLOW[model] or 15) then return nil, "too slow, so it is probably not on the GPU" end
  return true
end

local commands = {}
function commands.run()
  local stop = os.time() + 60 * tonumber(arg[2] or "25")
  local out, rc = run("timeout 180 " .. q(FINDER) .. " search 'a finite set maps into a smaller finite set' -k 3")
  if rc ~= 0 or not out:find("card_lt", 1, true) then print("stopped: the lemma finder is not working\n" .. out:sub(1, 300)); os.exit(1) end
  for _, model in ipairs(MODELS) do
    local left = math.min((LIMIT * 60 - spent(model)) // 60, (stop - os.time()) // 60)
    if count(model) < SAMPLES * #lemmas and left >= 1 then
      local ok, why = ready(model)
      if not ok then print("stopped before " .. model .. ": " .. why); os.exit(1) end
      local quoted = {}
      for i, l in ipairs(lemmas) do quoted[i] = q(l) end
      io.stdout:write(("== %s, %d attempts done, up to %d minutes\n"):format(model, count(model), left)); io.stdout:flush()
      local p = io.popen("cd " .. q(ROOT) .. " && LEMMA_FINDER=" .. q(q(FINDER)) .. " SAMPLES=" .. SAMPLES .. " ROUNDS=" .. ROUNDS
        .. " MINUTES=" .. left .. " MAX_TOKENS=" .. get(".max_tokens") .. " lua scripts/local_prover.lua " .. q(model) .. " " .. URL
        .. " " .. q(file(model)) .. " " .. table.concat(quoted, " ") .. " 2>&1")
      for line in p:lines() do print(line) end
      if not p:close() then print("stopped: the prover ended early"); os.exit(1) end
    end
    if os.time() >= stop then break end
  end
  commands.report()
end
function commands.report()
  print("model | attempts run | pass@1 | pass@2 | pass@4 | median s per attempt | tokens")
  for _, model in ipairs(MODELS) do
    if count(model) > 0 then
      local row = run("jq -rs --argjson n " .. #lemmas .. " 'def p(k): [.[]|select(.proved and .sample<=k)|.lemma]|unique|length; "
        .. "[length, \"\\(p(1))/\\($n)\", \"\\(p(2))/\\($n)\", \"\\(p(4))/\\($n)\", (map(.seconds)|sort|.[length/2|floor]), (map(.tokens)|add)]|join(\" | \")' " .. q(file(model)))
      print(model .. " | " .. row:gsub("%s+$", ""))
    end
  end
end
if not commands[arg[1]] then io.stderr:write("usage: local_compare.lua run [minutes] | report\n"); os.exit(2) end
commands[arg[1]]()
