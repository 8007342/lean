-- Splitting a proof into smaller lemmas: the text side, with no Lean and no model, so that it can be tested alone.
--
-- A model may hand in an outline whose hard steps are `sorry`. Lean checks the rest; `extract_goal` prints each gap
-- as a statement; each statement becomes a lemma of its own; the outline then uses those lemmas, and Lean checks
-- that it really closes the original goal with them. Only the proof of the original statement is ever published,
-- after Lean has checked the whole of it, lemmas included.
local M = {}

-- The display settings that make `extract_goal` print statements Lean can read back in.
M.PRINT = "set_option pp.numericTypes true\nset_option pp.coercions.types true\nset_option pp.funBinderTypes true\nset_option pp.mvars false\n"

local function word_at(s, i, w) return s:sub(i, i + #w - 1) == w and not s:sub(i - 1, i - 1):match("[%w_.']") and not s:sub(i + #w, i + #w):match("[%w_.'!?]") end

-- The gaps in a proof: every `sorry` that is a word of its own. A gap is a tactic when it stands at the start of a
-- line, after `by`, after `;`, `=>` or `·`; otherwise it is a term.
function M.holes(body)
  local list, i = {}, 1
  while true do
    i = body:find("sorry", i, true)
    if not i then break end
    if word_at(body, i, "sorry") then
      local before = body:sub(1, i - 1):match("([^\n]*)$")
      local tactic = before:match("^%s*$") or before:match("%f[%w_]by%s*$") or before:match(";%s*$")
        or before:match("=>%s*$") or before:match("·%s*$")
      list[#list + 1] = { at = i, tactic = tactic ~= nil }
    end
    i = i + 5
  end
  return list
end

-- The proof with gap k replaced by `tac(k)`, which must be a tactic; in a term position it is wrapped in `(by ...)`.
function M.fill(body, tac)
  local out, last = {}, 1
  for k, h in ipairs(M.holes(body)) do
    out[#out + 1] = body:sub(last, h.at - 1)
    out[#out + 1] = h.tactic and tac(k) or ("(by " .. tac(k) .. ")")
    last = h.at + 5
  end
  out[#out + 1] = body:sub(last)
  return table.concat(out)
end

-- The statements `extract_goal` printed, in order: everything after the theorem's name, up to ` := sorry`.
function M.extracted(out)
  local list = {}
  for s in out:gmatch("theorem [^%s]-extracted_[%d_]+(.-) := sorry") do list[#list + 1] = s end
  return list
end

-- The file with the display settings, put just before the first `namespace`, or after the imports.
function M.with_print(head)
  local i = head:find("\nnamespace ", 1, true)
  if i then return head:sub(1, i) .. M.PRINT .. head:sub(i + 1) end
  local last = 0
  for e in head:gmatch("import [^\n]*\n()") do last = e end
  return head:sub(1, last - 1) .. M.PRINT .. head:sub(last)
end

-- A lemma for gap k: `theorem <name> <statement> := by` with `sorry`, ready for a worker.
function M.stub(name, statement) return "theorem " .. name .. statement .. " := by\n  sorry\n" end

-- Puts proved lemmas in place of their stubs. `proved[name]` is the text that proves it, helpers included.
function M.assemble(text, stubs, proved)
  for name, stub in pairs(stubs) do
    local i, j = text:find(stub, 1, true)
    if not i or not proved[name] then return nil end
    text = text:sub(1, i - 1) .. proved[name] .. text:sub(j + 1)
  end
  return text
end

-- The middle of a file, between a known start and a known end: what a worker wrote in place of `sorry`.
function M.middle(text, prefix, suffix)
  if text:sub(1, #prefix) ~= prefix or text:sub(-#suffix) ~= suffix or #text < #prefix + #suffix then return nil end
  return text:sub(#prefix + 1, #text - #suffix)
end

function M.self_test(check)
  local h = M.holes("  constructor\n  · sorry\n  · exact ⟨a + 1, by sorry⟩\n  have := f sorry\n  sorryAx\n  sorry")
  check("gaps are found, as tactics or terms", #h == 4 and h[1].tactic and h[2].tactic and not h[3].tactic and h[4].tactic)
  check("gaps are filled", M.fill("  · sorry\n  exact f sorry", function(k) return "apply s" .. k end) == "  · apply s1\n  exact f (by apply s2)")
  local out = "theorem A.t.extracted_1_1 (a : ℝ)\n  (h : 0 < a) : (0 : ℝ) ≤ a := sorry\ntheorem A.t.extracted_1_3 (b : ℕ) : b = b := sorry\nx.lean:1:1: warning: declaration uses `sorry`"
  local e = M.extracted(out)
  check("printed gaps are read", #e == 2 and e[1] == " (a : ℝ)\n  (h : 0 < a) : (0 : ℝ) ≤ a" and e[2] == " (b : ℕ) : b = b")
  check("display settings go before the namespace", M.with_print("import X\n\nnamespace N\n"):find("pp.numericTypes true\nset_option pp.coercions.types true\nset_option pp.funBinderTypes true\nset_option pp.mvars false\nnamespace N", 1, true) ~= nil)
  check("or after the imports", M.with_print("import X\nimport Y\n\ntheorem"):find("import Y\nset_option", 1, true) ~= nil)
  local stubs = { s1 = M.stub("s1", " : True") }
  check("lemmas are put in place", M.assemble("a\n" .. stubs.s1 .. "b", stubs, { s1 = "theorem s1 : True := by\n  trivial\n" }) == "a\ntheorem s1 : True := by\n  trivial\nb"
    and M.assemble("a", stubs, {}) == nil)
  check("the middle of a file is found", M.middle("PREmidSUF", "PRE", "SUF") == "mid" and M.middle("XREmidSUF", "PRE", "SUF") == nil)
end

return M
