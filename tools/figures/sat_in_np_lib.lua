-- The example of lean/explain/sat-in-np.md: (x or not y) and (y or z), with the names 0, 1 and 10 as in lean/LeanBoard/PNP/SATTest.lean.
-- `items` and `chosen` are those of SATCheck.lean and SATLookup.lean, `encode` and `decode` those of Defs/SAT.lean and SATCode.lean.
local M = {}
M.names = { x = '0', y = '1', z = '10' }
M.formula = { { { 'x', 1 }, { 'y', 0 } }, { { 'y', 1 }, { 'z', 1 } } }
M.bits = { ['0'] = '00', ['1'] = '01', [','] = '10', [';'] = '11' }
function M.word(l) return (l[2] == 1 and '' or 'not ') .. l[1] end
-- The signs of a clause: "," ends a literal, ";" ends the clause.
function M.signs(c)
  local t = {}
  for _, l in ipairs(c) do for b in (M.names[l[1]] .. l[2]):gmatch('.') do t[#t + 1] = b end; t[#t + 1] = ',' end
  t[#t + 1] = ';'
  return t
end
function M.encode(f)
  local t = {}
  for _, c in ipairs(f) do for _, s in ipairs(M.signs(c)) do t[#t + 1] = M.bits[s] end end
  return table.concat(t)
end
-- The items of a certificate: a bit, or "|" for a mark.
function M.items(w)
  local t = {}
  for i = 1, #w - 1, 2 do t[#t + 1] = w:sub(i, i) == '1' and '|' or w:sub(i + 1, i + 1) end
  return t
end
-- One walk through the list back to front, as `walk`: is the name in it?
function M.chosen(w, name)
  local L, n, r, ok, f = M.items(w), name:reverse(), '', true, false
  for i = #L, 1, -1 do
    if L[i] == '|' then
      if n == '' then f = f or ok end
      n, r, ok = r:reverse() .. n, '', true
    elseif n == '' then ok = false
    else ok = ok and n:sub(1, 1) == L[i]; r = n:sub(1, 1) .. r; n = n:sub(2) end
  end
  return f
end
function M.value(w, l) return M.chosen(w, M.names[l[1]]) == (l[2] == 1) end
function M.clause(w, c) for _, l in ipairs(c) do if M.value(w, l) then return true end end return false end
-- Why a string is no code of a formula, or nil if it is one.
function M.fault(x)
  if #x % 2 == 1 then return 'one bit is left over' end
  local n, c = 0, 0
  for i = 1, #x, 2 do
    local s = x:sub(i, i + 1)
    if s:sub(1, 1) == '0' then n = n + 1
    elseif s == '10' then if n == 0 then return 'an end with no literal' end; n, c = 0, c + 1
    else if n > 0 then return 'a literal without its end' end; c = 0 end
  end
  if n > 0 then return 'a literal without its end' end
  if c > 0 then return 'a clause without its end' end
end
return M
