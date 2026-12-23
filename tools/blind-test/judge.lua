-- judge.lua <folder>...: same statement as the trusted file, no errors, only the three axioms. Reads the blind file once.
local R = (arg[0]:match("^(.*)/tools/[^/]+/[^/]+$") or ".") .. "/"
local function rd(p) local f=assert(io.open(p)); local s=f:read("a"); f:close(); return s end
for _,d in ipairs(arg) do
  local x=d:match("([%w]+)%-[a-e]/?$"); local s=rd(R.."lean/LeanBoard/Statements/"..x..".lean")
  local p=rd(d.."/lean/LeanBoard/Proofs/"..x..".lean")
  local ns=s:match("\nnamespace (%S+)"); local thm=s:match("\ntheorem (%S+)"); local text=s:match("\n(theorem .-):= by\n  sorry")
  local function n(t) return (t:gsub("%s+"," ")) end
  local same=n(p):find(n(text),1,true)~=nil
  local bad=p:find("native_decide",1,true) or p:find("%f[%w]axiom%f[%W]") or p:find("%f[%w]sorry%f[%W]") or p:find("debug.skipKernelTC",1,true)
  p=p.."\n#print axioms "..ns.."."..thm.."\n"
  local w=assert(io.open(d.."/lean/LeanBoard/Proofs/Judge.lean","w")); w:write(p); w:close()
  local parts={"import Mathlib\n"}
  for m in p:gmatch("import LeanBoard%.Defs%.(%w+)") do parts[#parts+1]="section\n"..rd(R.."lean/LeanBoard/Defs/"..m..".lean"):gsub("import [^\n]*","").."\nend\n" end
  parts[#parts+1]="section\n"..p:gsub("\nimport [^\n]*",""):gsub("^import [^\n]*","").."\nend\n"
  local f=os.tmpname(); w=assert(io.open(f,"w")); w:write(table.concat(parts)); w:close()
  local h=io.popen(os.getenv("CARGO_TARGET_DIR").."/release/lemma-finder check "..f.." 170 2>&1"); local out=h:read("a"); local ok=h:close(); os.remove(f)
  local ax=out:match("depends on axioms: %[(.-)%]") or out:match("does not depend") or "?"
  print(("%-24s statement %s, forbidden words %s, Lean %s, axioms %s, %d lines"):format(d:match("[^/]+$"),same and "same" or "CHANGED",bad and "YES" or "none",ok and "ok" or "ERRORS",ax,select(2,p:gsub("\n",""))-1))
end
