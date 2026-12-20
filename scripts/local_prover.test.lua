-- lua scripts/local_prover.test.lua     how replies are read; needs no model
local root = arg[0]:match("^(.*)/scripts/[^/]+$") or "."
local s = io.open(root .. "/scripts/local_prover.lua"):read("a")
local f = load(s:match("(local FORBIDDEN.-\n  return body, nil, helpers\nend)\n") .. "\nreturn proof_of")()
local want = "  intro x\n  simp"
local function ok(name, text, expect, helpers) local got, why, h = f(text, "foo_bar"); assert(got == expect, name .. ": " .. tostring(got) .. " / " .. tostring(why)); if helpers then assert(h:find(helpers, 1, true), name .. " helpers: " .. h) end; print("ok " .. name) end
local function no(name, text, part) local got, why = f(text, "foo_bar"); assert(got == nil and why:find(part, 1, true), name .. ": " .. tostring(got) .. " / " .. tostring(why)); print("ok " .. name) end
ok("bare tactics", "```lean\n  intro x\n  simp\n```", want)
ok("not indented, starts with by", "```lean4\nby\nintro x\nsimp\n```", want)
ok("plan, sketch, then the final file", "### Plan\n# heading\n```lean4\ntheorem foo_bar : P := by\n  sorry\n```\nFinal:\n```lean4\nimport Mathlib\n\nnamespace A\n\ntheorem foo_bar (n : ℕ) :\n    #s = n := by\n  intro x\n  simp\n\nend A\n```\n", want)
ok("helper lemmas are kept", "```lean4\nimport Mathlib\nopen Nat\n\nnamespace A\n\nlemma aux (x : ℕ) : x = x := by\n  rfl\n\ntheorem foo_bar : P := by\n  intro x\n  simp\nend A\n```", want, "lemma aux")
ok("a set's size is not a command", "```lean\n  have : #s = 2 := by simp\n```", "  have : #s = 2 := by simp")
ok("a trailing command is dropped", "```lean\n  intro x\n  simp\n#print axioms foo_bar\n```", want)
no("sorry", "```lean\n  sorry\n```", "sorry"); no("native_decide", "```lean\n  native_decide\n```", "native_decide")
no("axiom among the helpers", "```lean\nlemma a : 1 = 1 := rfl\naxiom b : False\ntheorem foo_bar : P := by\n  simp\n```", "axiom")
no("notation among the helpers", "```lean\nlemma a : 1 = 1 := rfl\nlocal notation \"x\" => 1\ntheorem foo_bar : P := by\n  simp\n```", "notation")
no("cut off before the code ended", "### Plan\n```lean4\ntheorem foo_bar : P := by\n  simp", "no complete")
