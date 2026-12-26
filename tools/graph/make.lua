-- Writes lean/graph.json: what each theorem and lemma of this project uses, as Lean itself sees it.
--
--   lua tools/graph/make.lua                 the project in lean/ must be built
--   lua tools/graph/make.lua --lean <dir>    read a built copy of the project elsewhere; nothing is written there
--
-- Run it after any change to a proof; scripts/graph.test.mjs says when it is out of date. It takes about 20 seconds.
-- tools/graph/Uses.lean reads the compiled proofs. This file only chooses which Mathlib theorems to name (RULE).
local function sh(cmd)
  local p = assert(io.popen(cmd)); local s = p:read("a")
  if not p:close() then error("failed: " .. cmd) end
  return s
end
local q = function(s) return "'" .. s:gsub("'", "'\\''") .. "'" end
local ROOT = sh("cd " .. q(arg[0]:match("^(.*)/[^/]*$") or ".") .. "/../.. && pwd"):gsub("\n", "")
local LEAN = arg[1] == "--lean" and assert(arg[2], "--lean needs a folder") or ROOT .. "/lean"

local MOST = 3 -- a theorem that more proofs than this use says little about any of them
local RULE = "A proof uses hundreds of Mathlib theorems, and most are plumbing. One is named here if at most " .. MOST ..
  " of our theorems use it and one of these holds: we gave it a plain name, here or in an explanation on this site; Mathlib’s own description gives it a name" ..
  " (a phrase in bold or italics, or the word theorem, inequality, principle, formula, criterion or test);" ..
  " or it is in Mathlib’s folders for number theory, combinatorics or permutation groups. Instances, aliases and generated lemmas are left out."
local FOLDERS = { "^Mathlib%.NumberTheory%.", "^Mathlib%.Combinatorics%.", "^Mathlib%.GroupTheory%.Perm%." }
local WORDS = { "theorem", "inequality", "principle", "formula", "criterion", "test" }

local function named(doc)
  if doc:find("Alias", 1, true) or doc:find("Eta-expanded", 1, true) or doc:find("Triangle inequality", 1, true) then return false end
  if doc:find("%*[^* ][^*]*%*") then return true end
  local first = " " .. (doc:gsub("`[^`]*`", ""):match("^(.-)%. ") or doc):lower() .. " " -- the first sentence, without code
  for _, w in ipairs(WORDS) do if first:find("%A" .. w .. "%A") then return true end end
  return false
end

-- What Lean says.
assert(sh("git -C " .. q(LEAN) .. " status --porcelain -- LeanBoard") == "", "LeanBoard has uncommitted changes: commit them first, so that the commit in graph.json is true")
local mods = sh("cd " .. q(LEAN) .. " && ls LeanBoard/Proofs/*.lean"):gsub("%.lean", ""):gsub("/", "."):gsub("\n", " ")
local out = sh("cd " .. q(LEAN) .. " && lake env lean --run " .. q(ROOT .. "/tools/graph/Uses.lean") .. " " .. mods)
local decl, order, theorem = {}, {}, {}
for line in out:gmatch("[^\n]+") do
  local f = {}
  for x in (line .. "\t"):gmatch("(.-)\t") do f[#f + 1] = x end
  if f[1] == "D" then
    decl[f[2]] = { key = f[2], name = f[2]:match(":(.*)"), kind = f[3], module = f[4], line = tonumber(f[5]), uses = {}, mathlib = {} }
    order[#order + 1] = decl[f[2]]
  elseif f[1] == "T" then theorem[f[2]] = { name = f[2], module = f[3], line = tonumber(f[4]), last = tonumber(f[5]), doc = f[6], by = {}, n = 0 } end
end
for kind, a, b in ("\n" .. out):gmatch("\n([OM])\t([^\t\n]+)\t([^\n]+)") do
  local d = assert(decl[a], a)
  local list = kind == "O" and d.uses or d.mathlib
  list[#list + 1] = kind == "O" and assert(decl[b], b) and b or b
end
table.sort(order, function(a, b) if a.module ~= b.module then return a.module < b.module end return a.line < b.line end)

-- One proof is one theorem of the board: its file and the files of its lemmas, LeanBoard.Proofs.X and below, and
-- LeanBoard.X and below where the proof imports those. Two proofs can share a folder with another name, as those of
-- LeanBoard/NS3D do. Then a file belongs to the first of them, in the order of lean/problems.json (as in scripts/site-lib.mjs).
local board, owner = {}, {}
for x in sh("jq -r '.problems[].module // empty' " .. q(ROOT .. "/lean/problems.json")):gmatch("[^\n]+") do board[#board + 1] = x; board[x] = true end
local function follow(x, path)
  local f = io.open(LEAN .. "/" .. path)
  if not f then return end
  local s = f:read("a"); f:close()
  for m in ("\n" .. s):gmatch("\nimport (LeanBoard%.[%w_.]+)") do
    if not m:find("^LeanBoard%.Proofs%.") and not m:find("^LeanBoard%.Defs%.") and not owner[x .. " " .. m] then
      owner[x .. " " .. m] = true; owner[m] = owner[m] or x
      follow(x, (m:gsub("%.", "/") .. ".lean"))
    end
  end
end
for _, x in ipairs(board) do
  for path in sh("cd " .. q(LEAN) .. " && ls -d LeanBoard/Proofs/" .. x .. ".lean $(ls LeanBoard/Proofs/" .. x .. "/*.lean 2>/dev/null)"):gmatch("[^\n]+") do follow(x, path) end
end
local function proof_of(module)
  local x = module:match("^LeanBoard%.Proofs%.(%w+)")
  if x then return x end
  x = module:match("^LeanBoard%.(%w+)%.")
  if x == "Defs" then return nil end
  return board[x] and x or owner[module] or x
end
local proofs, folders = {}, { "LeanBoard/Proofs", "LeanBoard/Defs" }
for _, d in ipairs(order) do
  local x = proof_of(d.module)
  if x then
    if not d.module:find("^LeanBoard%.Proofs%.") then folders[#folders + 1] = (d.module:gsub("%.", "/") .. ".lean") end
    proofs[x] = proofs[x] or { seen = {}, n = 0 }
    for _, t in ipairs(d.mathlib) do
      if not proofs[x].seen[t] then proofs[x].seen[t] = true; proofs[x].n = proofs[x].n + 1 end
      if not theorem[t].by[x] then theorem[t].by[x] = true; theorem[t].n = theorem[t].n + 1 end
    end
  end
end

local explained = {}
for n in sh("jq -r '.[] | .decl // empty' " .. q(ROOT .. "/lean/explain/refs.json")):gmatch("[^\n]+") do explained[n] = true end
for n in sh("jq -r '.mathlib | keys[]' " .. q(ROOT .. "/lean/graph-context.json")):gmatch("[^\n]+") do explained[n] = true end
local function keep(t)
  if t.n > MOST or t.n == 0 or t.line == 0 then return false end
  if explained[t.name] or named(t.doc) then return true end
  for _, f in ipairs(FOLDERS) do if t.module:find(f) then return not t.doc:find("Alias", 1, true) end end
  return false
end

-- JSON, one declaration a line, always in the same order.
local ESC = { ['"'] = '\\"', ["\\"] = "\\\\" }
local str = function(s) return '"' .. s:gsub('[%c"\\]', function(c) return ESC[c] or ("\\u%04x"):format(c:byte()) end) .. '"' end
local function strs(l) table.sort(l); local o = {}; for i, s in ipairs(l) do o[i] = str(s) end return "[" .. table.concat(o, ", ") .. "]" end
local function lines(l) return "[\n    " .. table.concat(l, ",\n    ") .. "\n  ]" end
local D, T, P, F, chosen = {}, {}, {}, {}, {}
for _, d in ipairs(order) do
  local kept = {}
  for _, t in ipairs(d.mathlib) do if keep(theorem[t]) then kept[#kept + 1] = t; if proof_of(d.module) then chosen[t] = true end end end
  D[#D + 1] = ("{ \"key\": %s, \"kind\": %s, \"line\": %d, \"uses\": %s, \"mathlib\": %s, \"mathlibAll\": %d }")
    :format(str(d.key), str(d.kind), d.line, strs(d.uses), strs(kept), #d.mathlib)
end
local names = {}
for n in pairs(chosen) do names[#names + 1] = n end
table.sort(names)
for _, n in ipairs(names) do
  local t = theorem[n]
  T[#T + 1] = ("{ \"name\": %s, \"module\": %s, \"line\": %d, \"last\": %d, \"doc\": %s }"):format(str(n), str(t.module), t.line, t.last, str(t.doc))
end
local ps = {}
for x in pairs(proofs) do ps[#ps + 1] = x end
table.sort(ps)
for _, x in ipairs(ps) do P[#P + 1] = ("%s: %d"):format(str(x), proofs[x].n) end
-- The git name of each file, so that a test can say when this data is older than the proofs.
for sha, path in sh("cd " .. q(LEAN) .. " && git ls-files -s -- " .. table.concat(folders, " ")):gmatch("%d+ (%x+) %d\t([^\n]+)") do F[#F + 1] = str(path) .. ": " .. str(sha) end
table.sort(F)

local f = assert(io.open(ROOT .. "/lean/graph.json", "w"))
f:write("{\n  \"about\": ", str("Generated by tools/graph/make.lua from the compiled proofs. Do not edit. `uses` and `mathlib` are the constants in the type and the value of a declaration."),
  ",\n  \"madeAt\": ", str(os.date("!%Y-%m-%d")),
  ",\n  \"commit\": ", str((sh("git -C " .. q(LEAN) .. " log -1 --format=%H -- LeanBoard"):gsub("\n", ""))),
  ",\n  \"lean\": ", str(sh("cat " .. q(LEAN .. "/lean-toolchain")):match(":(%S+)")),
  ",\n  \"mathlib\": ", str((sh("jq -r '.packages[] | select(.name == \"mathlib\") | .inputRev' " .. q(LEAN .. "/lake-manifest.json")):gsub("\n", ""))),
  ",\n  \"mathlibRev\": ", str((sh("jq -r '.packages[] | select(.name == \"mathlib\") | .rev' " .. q(LEAN .. "/lake-manifest.json")):gsub("\n", ""))),
  ",\n  \"rule\": ", str(RULE),
  ",\n  \"mathlibTheorems\": {\n    ", table.concat(P, ",\n    "), "\n  }",
  ",\n  \"files\": {\n    ", table.concat(F, ",\n    "), "\n  }",
  ",\n  \"declarations\": ", lines(D),
  ",\n  \"theorems\": ", lines(T), "\n}\n")
f:close()
print(("wrote lean/graph.json: %d declarations of ours, %d Mathlib theorems named"):format(#D, #T))
