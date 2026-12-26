#!/usr/bin/env lua
-- Did a prover leave the statements alone? Every theorem that had `sorry` in the committed version of a file must stand in the
-- working copy with the same words, and Lean must accept it with the three standard axioms only.
--
--   lua scripts/same_statements.lua <commit> LeanBoard.NS2D ModeAlgebra [module ...]
local ROOT = (arg[0]:match("^(.*)/scripts/[^/]+$") or ".")
local function sh(c) local p = io.popen(c .. " 2>&1 < /dev/null"); local o = p:read("a"); local ok = p:close(); return o, ok end
local commit, ns = arg[1], arg[2]
if not (commit and ns and arg[3]) then io.stderr:write("usage: same_statements.lua <commit> <namespace> <module> ...\n"); os.exit(2) end
local function flat(s) return (s:gsub("%s+", " ")) end
local names, out, mods, bad = {}, {}, {}, 0
for i = 3, #arg do
  local mod = ns .. "." .. arg[i]
  local path = "lean/" .. mod:gsub("%.", "/") .. ".lean"
  local old, ok = sh("git -C " .. ROOT .. " show " .. commit .. ":" .. path)
  assert(ok, old)
  local f = assert(io.open(ROOT .. "/" .. path)); local new = flat(f:read("a")); f:close()
  mods[#mods + 1] = mod; out[#out + 1] = "import " .. mod
  for stmt in ("\n" .. old):gmatch("\n(theorem [^\n].-:= by)\n  sorry\n") do
    -- compared up to `:=`, so that a proof may also be a term
    local name = stmt:match("^theorem ([^%s({%[:]+)")
    names[#names + 1] = name
    if not new:find(flat(stmt:sub(1, -4)), 1, true) then print("CHANGED: " .. name); bad = bad + 1 end
  end
end
assert(#names > 0, "no theorem with sorry in the committed files")
for _, n in ipairs(names) do out[#out + 1] = "#print axioms " .. ns .. "." .. n end
local built, okb = sh("cd " .. ROOT .. "/lean && lake build " .. table.concat(mods, " "))
if not okb then for l in built:gmatch("[^\n]*error[^\n]*") do print(l) end; print("NOT ok: the build"); os.exit(1) end
sh("mkdir -p " .. ROOT .. "/lean/.lake/tmp-draft")
local rel = ".lake/tmp-draft/Same" .. arg[3] .. ".lean"
local f = assert(io.open(ROOT .. "/lean/" .. rel, "w")); f:write(table.concat(out, "\n") .. "\n"); f:close()
local said = sh("cd " .. ROOT .. "/lean && lake env lean " .. rel)
local clean = 0
for list in said:gmatch("depends on axioms: %[(.-)%]") do
  local ok = true
  for a in list:gmatch("[%w_.]+") do if a ~= "propext" and a ~= "Classical.choice" and a ~= "Quot.sound" then ok = false end end
  if ok then clean = clean + 1 end
end
for _ in said:gmatch("does not depend on any axioms") do clean = clean + 1 end
if bad > 0 or clean ~= #names then print(said); print("NOT ok: " .. #names .. " theorems, " .. bad .. " changed, " .. clean .. " with standard axioms only"); os.exit(1) end
print("ok: " .. #names .. " statements unchanged since " .. commit .. ", proved, standard axioms only: " .. table.concat(names, ", "))
