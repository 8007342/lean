#!/usr/bin/env lua
-- Prints the goals of trial 3 (plan/mathlib-access.md) as a Markdown table, chosen by rule, not by hand:
--   lemma  the last theorem of every lemma file of a solved problem
--   gap    the first `have` in that theorem's proof whose value is a tactic block (`:= by`)
--   lua scripts/hammer_lemmas.lua
-- Needs sha256sum. The hash covers the statement text with runs of whitespace made one space.
local ROOT = arg[0]:match("^(.*)/scripts/[^/]+$") or "."
local BASE = ROOT .. "/lean/LeanBoard/Proofs/"

local function capture(cmd)
  local p = assert(io.popen(cmd, "r")); local out = p:read("a"); assert(p:close(), "failed: " .. cmd); return out
end
local function read(path) local f = assert(io.open(path)); local s = f:read("a"); f:close(); return s end
local function sha(text)
  local tmp = os.tmpname(); local f = assert(io.open(tmp, "w")); f:write(text); f:close()
  local out = capture("sha256sum < " .. tmp):sub(1, 12); os.remove(tmp); return out
end
local function squash(s) return (s:gsub("%s+", " "):gsub("^ ", ""):gsub(" $", "")) end
-- Blanks comments, keeping line breaks, so that prose cannot be taken for Lean.
local function strip(s)
  local blank = function(c) return (c:gsub("[^\n]", " ")) end
  return (s:gsub("/%-.-%-/", blank):gsub("%-%-[^\n]*", blank))
end
-- Position of the first `:=` outside brackets, from `from`.
local function assign(s, from)
  local depth = 0
  for i = from, #s do
    local c = s:sub(i, i)
    if c:find("[%(%[{]") then depth = depth + 1 elseif c:find("[%)%]}]") then depth = depth - 1
    elseif depth == 0 and s:sub(i, i + 1) == ":=" then return i end
  end
end
local function lines(s)
  local n = 0
  for l in s:gmatch("[^\n]+") do if l:find("%S") then n = n + 1 end end
  return n
end

local function last_theorem(s)
  local at
  for pos in ("\n" .. s):gmatch("\n()theorem ") do at = pos - 1 end
  if not at then return end
  local stop = s:find("\n%S", at + 1)
  while stop and s:sub(stop + 1):match("^|") do stop = s:find("\n%S", stop + 1) end
  local body = s:sub(at, stop or #s)
  local eq = assert(assign(body, 1), "no := in theorem")
  return body:match("^theorem%s+(%S+)"), squash(body:sub(1, eq - 1)), body:sub(eq + 2)
end

local function first_have(proof)
  local from = 1
  while true do
    local a, b, indent = proof:find("\n([^\n%w]*)have%s", from)
    if not a then return end
    local eq = assign(proof, b)
    if eq and proof:find("^:=%s*by%f[%W]", eq) then
      local col, out, first = utf8.len(indent), {}, true
      for l in (proof:sub(eq + 2) .. "\n"):gmatch("([^\n]*)\n") do
        if not first and l:find("%S") and #l:match("^ *") <= col then break end
        out[#out + 1], first = l, false
      end
      local text = squash(proof:sub(b + 1, eq - 1))
      return text:match("^([^%s:]+)") or "this", text, table.concat(out, "\n")
    end
    from = b
  end
end

local function has_theorem(raw)
  local s = "\n" .. strip(raw)
  return s:find("\ntheorem ") or s:find("\nlemma ") or s:find("\nprivate theorem ") or s:find("\nprivate lemma ")
end

local rows, count = {}, { lemma = 0, gap = 0 }
for path in capture("find '" .. BASE .. "' -mindepth 2 -name '*.lean' | LC_ALL=C sort"):gmatch("[^\n]+") do
  local raw, id = read(path), path:sub(#BASE + 1):gsub("%.lean$", "")
  local imports, uses = {}, false
  for m in raw:gmatch("import LeanBoard%.(%S+)") do
    imports[#imports + 1] = "`" .. m .. "`"
    -- A file with definitions only, such as Erdos835Known/Basic, brings no lemma.
    if m:find("^Proofs%.") and has_theorem(read(BASE .. m:gsub("^Proofs%.", ""):gsub("%.", "/") .. ".lean")) then uses = true end
  end
  local name, statement, proof = last_theorem(strip(raw))
  -- Helper theorems stated before the planned one in the same file.
  local _, helpers = ("\n" .. strip(raw)):gsub("\n[private ]*theorem ", "")
  local _, small = ("\n" .. strip(raw)):gsub("\n[private ]*lemma ", "")
  helpers = helpers + small - 1
  if name then
    local function add(kind, label, text, block)
      count[kind] = count[kind] + 1
      rows[#rows + 1] = { uses = uses, text = ("| `%s` | %s | `%s` | `%s` | %d | %d | %s |"):format(
        id, kind, label, sha(text), lines(block), helpers, #imports > 0 and table.concat(imports, ", ") or "none") }
    end
    add("lemma", name, statement, proof:gsub("^%s*by%s", "", 1))
    local h, text, block = first_have(proof)
    if h then add("gap", h, text, block:gsub("^%s*by%s", "", 1)) end
  end
end
print(("%d goals: %d planned lemmas and %d gaps."):format(#rows, count.lemma, count.gap))
for _, part in ipairs { { false, "Needs no earlier lemma of ours" }, { true, "Imports an earlier proof file of ours" } } do
  print("\n### " .. part[2] .. "\n\n| File | Kind | Name | Statement hash | Lines of our proof | Helpers in the file | Project imports |\n|---|---|---|---|---|---|---|")
  for _, r in ipairs(rows) do if r.uses == part[1] then print(r.text) end end
end
