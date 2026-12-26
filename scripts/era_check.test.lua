-- lua scripts/era_check.test.lua     the allowlist checker on lean/LeanBoard/FermatEra/CheckTest.lean
-- The list is read the same way here and in lean/EraCheck.lean; then Lean says the theorem with primes and gcd
-- passes and the one with Real.sqrt is refused; the exponent 4 passes through the library. Needs lake; about 30 s.
local root = arg[0]:match("^(.*)/scripts/[^/]+$") or "."
local E = dofile(root .. "/scripts/era_check.lua")
local function ok(name, cond, detail)
  if not cond then print("FAIL: " .. name .. (detail and ("\n" .. detail) or "")); os.exit(1) end
  print("ok: " .. name)
end

local cwd = io.popen("cd " .. root .. " && pwd"):read("l")
local list = cwd .. "/lean/FermatEra/test-allowlist.txt"
local allowed = E.read_allow(list)
ok("a listed name is allowed", allowed("Nat.Prime") and allowed("Eq.refl"))
ok("a prefix allows its namespace", allowed("Nat.gcd_comm") and allowed("Lean.Omega.LinearCombo.eval"))
ok("include reads the base list", allowed("propext"))
ok("other names are not", not allowed("Real.sqrt") and not allowed("Nat.Prime.two_le") and not allowed("Complex"))
ok("names of ours are", allowed("LeanBoard.FermatEra.CheckTest.Ok.small"))

local base = E.read_allow(cwd .. "/lean/FermatEra/allowlist.txt")
ok("NormNum only allows named helpers", base("Mathlib.Meta.NormNum.isInt_add")
  and not base("Mathlib.Meta.NormNum.isInt_emod"))
local M = "LeanBoard.FermatEra.CheckTest"
local out, code = E.check(M, list, { M .. ".Ok" })
ok("primes and gcd pass", code == 0 and out:find("ok: %d+ constants, all allowed"), out)
out, code = E.check(M, list, { M .. ".usesPlanted" }, false)
ok("a local axiom behind a theorem is refused",
  code == 1 and out:find("forbidden: local axiom " .. M .. ".planted used by " .. M .. ".usesPlanted", 1, true), out)
out, code = E.check(M, list, { M .. ".Bad" }, false)
ok("Real.sqrt is refused", code == 1 and out:find("Real.sqrt\tused by " .. M .. ".Bad.sqrt_four", 1, true), out)
ok("nothing allowed is reported", not out:find("\n  Eq\t", 1, true) and not out:find("Nat.Prime", 1, true), out)
out, code = E.check(M, cwd .. "/lean/FermatEra/allowlist.txt", { M .. ".Ok" }, false)
ok("the base alone refuses Nat.Prime", code == 1 and out:find("Nat.Prime\tused by", 1, true), out)
out, code = E.check(M, list, { M .. ".Bad" }, false)
ok("plumbing lets instances of ℝ through, never ℝ itself",
  code == 1 and out:find("allowed as plumbing", 1, true) and out:find("\n  Real\tused by", 1, true)
    and not out:find("Real.instField", 1, true), out)
out, code = E.check("LeanBoard.FermatEra.Calibration.Four", cwd .. "/lean/FermatEra/allowlist.txt", {}, false)
ok("the exponent 4 passes with the library, which is not entered",
  code == 0 and out:find("from the library", 1, true) and not out:find("PythagoreanTriple", 1, true), out)
out, code = E.check("LeanBoard.Proofs.FermatRightTriangle", cwd .. "/lean/FermatEra/allowlist.txt", {}, false)
ok("the same proof without the library is refused",
  code == 1 and out:find("PythagoreanTriple.coprime_classification'\tused by", 1, true), out)
out, code = E.check("LeanBoard.FermatEra.Calibration.Blind", cwd .. "/lean/FermatEra/allowlist.txt", {}, false)
ok("the blind proof of the exponent 4 passes with the library", code == 0 and out:find("from the library", 1, true), out)
