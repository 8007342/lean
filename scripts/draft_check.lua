#!/usr/bin/env lua
-- Does a proof prove the planned statement? For every theorem of a draft (`sorry` in place of the proof) that the given modules
-- prove, Lean must accept the proof for the draft's own words, with the three standard axioms only.
--
--   lua scripts/draft_check.lua lean/LeanBoard/Drafts/NS2D.lean LeanBoard.NS2D Heat GalerkinCancel ...
--       draft file, namespace of the proofs (also the folder of the modules), modules
-- Build job: run it for one or a few modules at a time. It says which theorems of the draft the modules do not have.
local ROOT = (arg[0]:match("^(.*)/scripts/[^/]+$") or ".")
local function read(p) local f = assert(io.open(p), "cannot read " .. p); local s = f:read("a"); f:close(); return s end
local function sh(cmd) local p = io.popen(cmd .. " 2>&1 < /dev/null"); local o = p:read("a"); local ok = p:close(); return o, ok end
local draft, ns = arg[1], arg[2]
if not (draft and ns and arg[3]) then io.stderr:write("usage: draft_check.lua <draft.lean> <namespace> <module> ...\n"); os.exit(2) end

local text, planned, order = read(ROOT .. "/" .. draft), {}, {}
for name, rest in ("\n" .. text):gmatch("\ntheorem ([%w_']+)(.-:= by)%f[%s]") do planned[name] = rest:sub(1, -7); order[#order + 1] = name end
local opens = {}
for l in text:gmatch("[^\n]+") do if l:match("^open ") then opens[#opens + 1] = l end end

local out, mods, found = {}, {}, {}
for i = 3, #arg do
  local m = ns .. "." .. arg[i]
  mods[#mods + 1] = m
  local src = read(ROOT .. "/lean/" .. m:gsub("%.", "/") .. ".lean")
  for name in ("\n" .. src):gmatch("\ntheorem ([%w_']+)") do if planned[name] then found[name] = true end end
end
for _, m in ipairs(mods) do out[#out + 1] = "import " .. m end
for _, o in ipairs(opens) do out[#out + 1] = o end
local n = 0
for _, name in ipairs(order) do
  if found[name] then
    n = n + 1
    out[#out + 1] = "example" .. planned[name] .. ":= by\n  first | exact " .. ns .. "." .. name .. " | (intros; apply " .. ns .. "." .. name .. " <;> assumption)"
    out[#out + 1] = "#print axioms " .. ns .. "." .. name
  end
end
assert(n > 0, "these modules prove nothing of the draft")
-- Lean may run in a container that sees the checkout and lean/.lake, but not /tmp.
sh("mkdir -p " .. ROOT .. "/lean/.lake/tmp-draft")
-- A name of its own for each run: two checks at the same time must not write the same file.
local rel = ".lake/tmp-draft/Check" .. arg[3] .. tostring({}):gsub("%W", "") .. ".lean"
local tmp = ROOT .. "/lean/" .. rel
local f = assert(io.open(tmp, "w")); f:write(table.concat(out, "\n") .. "\n"); f:close()
local built, okb = sh("cd " .. ROOT .. "/lean && lake build " .. table.concat(mods, " "))
if not okb or built:find("declaration uses `sorry`", 1, true) then
  for l in built:gmatch("[^\n]+") do if l:find("error") or l:find("sorry") then print(l) end end
  print("NOT ok: the build"); os.exit(1)
end
local said = sh("cd " .. ROOT .. "/lean && lake env lean " .. rel)
os.remove(tmp)
local clean = 0
for list in said:gmatch("depends on axioms: %[(.-)%]") do
  local ok = true
  for a in list:gmatch("[%w_.]+") do if a ~= "propext" and a ~= "Classical.choice" and a ~= "Quot.sound" then ok = false end end
  if ok then clean = clean + 1 end
end
for _ in said:gmatch("does not depend on any axioms") do clean = clean + 1 end
if said:find("error") or clean ~= n then print(said); print("NOT ok: " .. n .. " theorems, " .. clean .. " with standard axioms"); os.exit(1) end
local names = {}
for _, name in ipairs(order) do if found[name] then names[#names + 1] = name end end
print("ok: " .. n .. " planned statements proved as written, standard axioms only: " .. table.concat(names, ", "))
