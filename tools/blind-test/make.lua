-- Makes a folder for proving a solved problem again without its proof: the statement, its definitions and two tools.
--   lua tools/blind-test/make.lua <Problem> <one|ultra> <folder>/<Problem>-<letter>
-- The search in it hides our own lemmas; `one` also hides the second layer and Lean as a judge. The folder is no wall: tell the writer
-- what not to open, and read the transcript afterwards. Then lua tools/blind-test/judge.lua <folder>...
local R = (arg[0]:match("^(.*)/tools/[^/]+/[^/]+$") or ".") .. "/"
local x,arm,d=arg[1],arg[2],arg[3]
os.execute(("mkdir -p '%s/scripts' '%s/lean/LeanBoard/Proofs' '%s/lean/LeanBoard/Defs'"):format(d,d,d))
local function rd(p) local f=assert(io.open(p)); local s=f:read("a"); f:close(); return s end
local function wr(p,s) local f=assert(io.open(p,"w")); f:write(s); f:close() end
local s=rd(R.."lean/LeanBoard/Statements/"..x..".lean")
s=s:gsub("/%-!.-%-/\n\n?","",1)
wr(d.."/lean/LeanBoard/Proofs/"..x..".lean",s)
for m in s:gmatch("import LeanBoard%.Defs%.(%w+)") do wr(d.."/lean/LeanBoard/Defs/"..m..".lean",rd(R.."lean/LeanBoard/Defs/"..m..".lean")) end
wr(d.."/scripts/warm_check.lua",rd(R.."scripts/warm_check.lua"))
local t=rd(R.."scripts/find_lemma.lua")
t=t:gsub('local query, goal, k, own, second','local query, goal, k, own, second = nil, nil, nil, "false", '..(arm=="one" and '"false"' or "nil"),1)
if arm=="one" then
  t=t:gsub('  if a == "%-%-goal" then i = i %+ 1; goal = arg%[i%]\n  elseif','  if',1):gsub('%-%-   lua scripts/find_lemma.lua "divisors.-\n',"",1):gsub("%-%- %-%-goal:.-\n","",1):gsub(' %[%-%-goal "%(x : T%) : P x"%]',"",1)
end
wr(d.."/scripts/find_lemma.lua",t)
