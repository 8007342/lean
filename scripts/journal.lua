#!/usr/bin/env lua
-- Refuses private data in anything this project publishes about how a proof was made.
--
--   lua scripts/journal.lua lint        check lean/journal, lean/explain and the generated pages
--   lua scripts/journal.lua self-test   check that each kind of private data is caught
--
-- It prints the file, the line and the rule, never the text it found. A pattern check cannot spot
-- a private fact written in plain words, so published text is also written to be published.

local ROOT = arg[0]:match("^(.*)/scripts/[^/]+$") or "."
local function q(s) return "'" .. s:gsub("'", "'\\''") .. "'" end
local function run(cmd)
  local p = io.popen(cmd); local out = p:read("a"); p:close()
  return (out:gsub("%s+$", ""))
end

local RULES = {
  { "file system path", "/home/%w" }, { "file system path", "/Users/%w" },
  { "file system path", "/tmp/%w" }, { "file system path", "/root/" },
  { "e-mail address", "[%w._%%+-]+@[%w-]+%.%a%a" },
  { "IP address", "%f[%d%.]%d%d?%d?%.%d%d?%d?%.%d%d?%d?%.%d%d?%d?%f[^%d%.]" },
  { "local address", "localhost" },
  { "private session link", "claude%.ai/code" },
  { "secret", "%f[%w]sk%-%w%w%w%w%w%w" }, { "secret", "gh[pousr]_%w%w%w%w" },
  { "secret", "Bearer %w" }, { "secret", "%-%-%-%-%-BEGIN" },
}
local LITERAL = {} -- values of this machine and user
for name, value in pairs({ ["host name"] = os.getenv("HOSTNAME") or "",
  ["git e-mail"] = run("git -C " .. q(ROOT) .. " config user.email") }) do
  if #value >= 6 then LITERAL[#LITERAL + 1] = { name, value } end
end

local KEYS = {}
for k in ([[role model ran_on problem lemmas lemma tokens_total tool_calls compile_attempts
  outcome times level modules run]]):gmatch("%S+") do KEYS[k] = true end
local FIELDS = {}
for k in ("trace_id span_id parent_span_id name start end attributes"):gmatch("%S+") do FIELDS[k] = true end

local function private(line)
  for _, r in ipairs(RULES) do if line:find(r[2]) then return r[1] end end
  for _, r in ipairs(LITERAL) do if line:find(r[2], 1, true) then return r[1] end end
end

-- A span line is flat JSON written by scripts/trace.lua; anything else is refused.
local function bad_span(line)
  local head, attrs = line:match('^{(.*),"attributes":{(.*)}}$')
  if not head then return "not a span line" end
  for k in head:gmatch('"([%w_]+)":') do if not FIELDS[k] then return "unknown field " .. k end end
  local rest = attrs:gsub('"([%w_.]+)":("[%w._:/+=-]*")', function(k) return KEYS[k] and "" or nil end)
    :gsub('"([%w_.]+)":(%d+)', function(k) return KEYS[k] and "" or nil end)
  if rest:find("[^,]") then return "unknown attribute, or free text in one" end
end

local function self_test()
  local span = '{"trace_id":"a","span_id":"b","parent_span_id":"","name":"lean.prove","start":"x","end":"y","attributes":{%s}}'
  local planted = { "see /home/someone/x", "/Users/someone", "/tmp/x", "mail me@example.org", "at 10.0.42.7 now", "10.0.42.7", "http://10.0.42.7:80/", "(10.0.42.7)", "host=10.0.42.7",
    "http://localhost:80", "https://claude.ai/code/session", "sk-abcdefgh", "ghp_abcdef", "Bearer abc", "-----BEGIN KEY" }
  for _, s in ipairs(planted) do assert(private(s), "missed planted item " .. s) end
  for _, s in ipairs({ "Lean v4.37.1 on 2026-12-20", "@[simp] theorem x", "3n - c√n", "0.1.2", "(a.2.2.2.1 : ℝ)", "(idxOf r).2.2.2.1" }) do
    assert(not private(s), "false alarm: " .. s)
  end
  assert(not bad_span(span:format('"role":"prover","lemma":1')))
  assert(bad_span(span:format('"prompt":"x"')), "unknown attribute accepted")
  assert(bad_span(span:format('"role":"some free text"')), "free text accepted")
  assert(bad_span("{}"), "malformed line accepted")
  print("ok: every planted item was caught")
end

local function lint()
  local bad, files = 0, 0
  local list = io.popen("cd " .. q(ROOT) .. " && find lean/journal lean/explain lean/themes.json lean/programme.json lean/motifs site -type f ! -name '*.woff2' ! -name '*.png' ! -name '*.webp' ! -name '*.jpg' 2>/dev/null | sort")
  for path in list:lines() do
    files = files + 1
    local n = 0
    for line in io.lines(ROOT .. "/" .. path) do
      n = n + 1
      local why = private(line) or (path:match("spans%.jsonl$") and bad_span(line))
      if why then bad = bad + 1; print(("%s:%d: %s"):format(path, n, why)) end
    end
  end
  list:close()
  if files == 0 then print("error: nothing to check"); os.exit(1) end
  if bad > 0 then print(bad .. " problems"); os.exit(1) end
  print("ok: no private data found in " .. files .. " files")
end

local commands = { lint = lint, ["self-test"] = self_test }
if not commands[arg[1]] then io.stderr:write("usage: journal.lua lint | self-test\n"); os.exit(2) end
commands[arg[1]]()
