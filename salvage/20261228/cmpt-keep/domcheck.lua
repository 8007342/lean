-- independent of the Lean files: maximum matching on every board with sides 2..6 and up to 3 squares missing (4: count failures)
local function covered(m,n,miss)
  local mate,adj={},{}
  for r=0,m-1 do for c=0,n-1 do if (r+c)%2==0 and not miss[r*n+c] then local t={}
    for _,d in ipairs{{0,1},{0,-1},{1,0},{-1,0}} do local a,b=r+d[1],c+d[2] if a>=0 and a<m and b>=0 and b<n and not miss[a*n+b] then t[#t+1]=a*n+b end end
    adj[#adj+1]=t end end end
  local function try(i,seen) for _,v in ipairs(adj[i]) do if not seen[v] then seen[v]=true if not mate[v] or try(mate[v],seen) then mate[v]=i return true end end end return false end
  for i=1,#adj do if not try(i,{}) then return false end end return true end
local tot,bad=0,0
for m=2,6 do for n=m,6 do local N=m*n local four=0
  local function go(k,from,miss,d,l) local D,L=(N+1)//2-d,N//2-l
    if D==L then local ok=covered(m,n,miss) if k<=3 then tot=tot+1 if not ok then bad=bad+1 end elseif not ok then four=four+1 end end
    if k==4 or (k==3 and N>20) then return end
    for i=from,N-1 do miss[i]=true local dark=(i//n+i%n)%2==0 go(k+1,i+1,miss,d+(dark and 1 or 0),l+(dark and 0 or 1)) miss[i]=nil end end
  go(0,0,{},0,0) if N%2==0 and N<=20 then print(m,n,"four missing, right numbers, not covered:",four) end end end
print("boards with at most three missing and right numbers",tot,"not covered",bad)
