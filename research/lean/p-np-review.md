# Review of P and NP Draft Definitions (`work/4047-pnpc`)

> Later, on 27 December 2026: gaps 1 and 3 below are closed. The witnesses, a question that depends on its input, and `P ⊆ NP` are proved in
> `lean/LeanBoard/PNP/`. Gap 2 is not: no proof here or in Mathlib compares the time of `FinTM2` with that of a tape machine.

- **Reviewed commit:** `b8fdd66` on `origin/work/4047-pnpc` (superseding `db80897`)
- **Reviewed files:** `lean/LeanBoard/Drafts/PNP.lean`, `research/lean/p-np-models.md`
- **Pinned Mathlib inspected:** Mathlib v4.37.1 (`Mathlib/Computability/Encoding.lean`, `Mathlib/Computability/StateTransition.lean`, `Mathlib/Computability/TuringMachine/StackTuringMachine.lean`, `Mathlib/Computability/TuringMachine/Computable.lean`)
- **Date:** 2026-12-26

## Executive Verdict

The **mathematical definitions** of `P`, `NP`, and `PolyTimeManyOneReduces` in `lean/LeanBoard/Drafts/PNP.lean` (`b8fdd66`) are **sound** as a TM2-based formalization of classical polynomial-time complexity over binary strings `{0, 1}*`: no definition collapses to empty or universal, no quantifier is swapped, and the certificate length bound and verifier input encoding avoid the known traps (such as unbounded witnesses or ambiguous pair encodings).

However, the draft is **not ready to promote to a board statement** until four concrete gaps are resolved:

1. **Zero non-vacuity or membership witnesses are proved** (`emptyLanguage ∈ P`, `universalLanguage ∈ NP`, `P ⊆ NP` are all left as prose comments; the three `example`s only evaluate `rfl` on functions and never touch `P`, `NP`, or `TM2ComputableInPolyTime`).
2. **No polynomial-time equivalence bridge** exists in Mathlib or here between Mathlib's multi-stack `FinTM2` (and 4-symbol `Bool ⊕ Bool` verifier input) and Cook's (2000) standard 1-tape/multi-tape binary Turing machine model; Mathlib's `TM2to1` proves *unbounded-time* computability equivalence only.
3. **`P ⊆ NP` is a mandatory safety gate before ever stating `P ≠ NP`:** as proved by a machine-checked counterexample below, small errors in `IsPolyTimeVerifier` can collapse `NP` to `∅`, making `P ≠ NP` trivially provable for the wrong reason unless `P ⊆ NP` is proved first.
4. **Minor hygiene/doc mismatches:** namespace `ComplexityTheoryDraft` instead of `LeanBoard.Drafts.PNP`, header wording claiming to follow Formal Conjectures while changing the pair encoding from binary (`6|x| + 3|w| + 1`) to 4-symbol `Bool ⊕ Bool` (`|x| + |w|`), and overstating the difficulty of `emptyLanguage_mem_P` (a 25-line Lean 4.37.1 proof is included below).

---

## Definition-by-Definition Judgement

| Definition in `PNP.lean` | Verdict | Assessment & Key Findings |
|---|---|---|
| `DecisionProblem := List Bool → Bool` | **Sound** | Standard total binary languages `{0, 1}* → {0, 1}`, including the empty string `[]` (length `0`). |
| `DecisionClass := Set DecisionProblem` | **Sound** | Standard set of languages. |
| `IsPolyTime` | **Sound (model-relative)** | Uniform fixed `FinTM2` + fixed `time : Polynomial ℕ` on `encodingList Bool` (length `|x|`) → `encodingBoolBool` (length `1`). Sound modulo the unproved `TM2 ↔ 1-tape TM` polynomial-time equivalence. |
| `P := { L \| IsPolyTime L }` | **Sound (model-relative)** | Captures polynomial-time decidable binary languages on `FinTM2`. Empty string `[]` is handled cleanly because `time.eval 0` can be any `c ∈ ℕ`. |
| `IsPolyTimeVerifier` | **Sound (model-relative)** | Uses `encodingProd (encodingList Bool) (encodingList Bool)` (4-symbol alphabet `Bool ⊕ Bool`, length `|x| + |w|`, injective and self-delimiting) and requires halting in `time.eval (|x| + |w|)` steps on **all** `(x, w)`. |
| `NP` | **Sound (model-relative)** | Quantifier order `∃ p : Polynomial ℕ, ∃ R, IsPolyTimeVerifier R ∧ ∀ x, L x = true ↔ ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true` matches Cook (2000) and Arora–Barak. |
| `IsPolyTimeStringFunction` | **Sound (model-relative)** | Uniform polynomial-time `List Bool → List Bool` on `encodingList Bool`. |
| `PolyTimeManyOneReduces` | **Sound (model-relative)** | Karp reducibility `A ≤_p B`. Reflexivity is already 2 lines from Mathlib's `Turing.idComputableInPolyTime`; transitivity requires polynomial-time `TM2` composition (not yet in Mathlib). |
| `emptyLanguage`, `universalLanguage`, `alwaysAcceptVerifier`, and the 3 `example`s | **Insufficient as sanity tests** | The three `example`s check `rfl` on constant functions and never mention `P`, `NP`, or `FinTM2`. They do not rule out `P = ∅` or `NP = ∅`. |

---

## Detailed Audit of Model, Encoding, Time Bound, and Verifier

### 1. Machine Model: Mathlib's `Turing.FinTM2`

Checked directly in `Mathlib/Computability/TuringMachine/Computable.lean` and `StackTuringMachine.lean`:

- **Uniformity:** `tm : FinTM2` and `time : Polynomial ℕ` are fields of `TM2ComputableInPolyTime`, quantified *outside* `outputsFun : ∀ a, ...`. A single finite machine and single polynomial must work for all input lengths. (No non-uniform advice loophole.)
- **Exact halting semantics (`EvalsToInTime`):** In `StateTransition.lean`, `EvalsToInTime tm.step (initList tm l) (some (haltList tm out)) m` requires `(flip bind tm.step)^[steps] (some (initList tm l)) = some (haltList tm out)` with `steps ≤ m`. Because `initList` has `l = some tm.main` while `haltList` has `l = none` (where `tm.step` returns `none`), `steps` is the **exact** halting step count (`≥ 1`), and non-halting or garbage-stack runs cannot satisfy `TM2OutputsInTime`.
- **Macro-step accounting (`TM2.step` vs elementary operations):** One `TM2.step` evaluates one `tm.m l : TM2.Stmt`, which is a finite tree of `push`/`pop`/`peek`/`load`/`branch` ending in `goto`/`halt`. Because `tm.Λ` is `Fintype`, `C_tm := max_{l ∈ Λ} depth(tm.m l)` is a machine-dependent constant independent of input length `|x|`. Thus `1` `TM2.step` equals `O(1)` elementary stack operations; polynomial time is preserved.
- **Subtle Mathlib quirk (`FinTM2` omits `Fintype (Γ k)` for auxiliary stacks `k ≠ k₀`) — verified non-bug:**
  In `Mathlib/Computability/TuringMachine/Computable.lean`, `FinTM2` has `[Γk₀Fin : Fintype (Γ k₀)]` with docstring *"Each internal stack is finite"*, but does **not** require `Fintype (Γ k)` for `k ≠ k₀`.
  - *Attack checked:* Could a machine set `Γ k_aux := List Bool` or `ℕ` on an auxiliary stack and pack unbounded data or an oracle into one stack symbol?
  - *Why the attack fails:* `initList` initializes every stack `k ≠ k₀` to `[]`. The only instruction that writes to stack `k` is `push k (f : σ → Γ k) q`. Since `Λ` and `σ` are `Fintype` and each `m l` is a finite `Stmt` tree, only finitely many `push k f` nodes exist, and each `f : σ → Γ k` has finite image `Finset.univ.image f`. Thus every symbol ever appearing on stack `k` belongs to a fixed finite subset `S_k ⊆ Γ k` determined solely by `tm`, and every `pop`/`peek` transition `σ → Option (Γ k) → σ` is only ever evaluated on the finite domain `σ × Option S_k`.
  - *Audit consequence:* This does **not** corrupt `P` or `NP`, but any future proof of `TM2 → 1-tape TM` polynomial-time simulation (or Human Proof card explaining `FinTM2`) must explicitly mention this restriction to reachable symbols, since `Fintype (Γ k)` is not an instance in `FinTM2`.
- **Missing Cook-equivalence bridge:** Mathlib's `TM2to1` (`StackTuringMachine.lean`) proves `TM1.eval (tr M) (trInit k L) = ...` (computability without time bounds), **not** polynomial-time simulation. Before publishing a Clay P vs NP statement based on `FinTM2`, either prove polynomial-time `TM2 ↔ TM1/TM0` simulation or prominently record the multi-stack `TM2` model choice in `lean/review-guide.json`.

### 2. Encodings

- **`encodingList Bool`:** `encode := id : List Bool → List Bool`, alphabet `Bool` (size 2), exact length `|x|`. No unary/exponential length distortion.
- **`encodingBoolBool`:** `encode b := [b]`, alphabet `Bool`, length `1`. Injective (`decode_encode`).
- **`encodingProd (encodingList Bool) (encodingList Bool)`:** `encode (x, w) = x.map .inl ++ w.map .inr` over 4-symbol alphabet `Bool ⊕ Bool`, length `|x| + |w|`.
  - Unambiguous and self-delimiting without a separator because `x` uses `Sum.inl` and `w` uses `Sum.inr` (`decode` recovers `x` via `filterMap Sum.getLeft?` and `w` via `filterMap Sum.getRight?`).
  - Uses a 4-symbol alphabet rather than `{0, 1}`, which is polynomial-time equivalent to binary delimiter encodings (such as Formal Conjectures' `6|x| + 3|w| + 1` encoding).
  - Note the order on the stack: `x` sits on top (head) and `w` sits below `x`. This makes `P ⊆ NP` straightforward: pop all `Sum.inl` symbols onto a scratch stack, drain and discard all `Sum.inr` symbols, restore `x`, and run the `P` decider.

### 3. Time Bounds and Strict `haltList` Discipline

- **`Polynomial ℕ`:** All coefficients are in `ℕ`, so `p.eval n` is monotone and nonnegative, `p.eval 0` is an arbitrary constant `c ∈ ℕ` (so `x = []` is not artificially forced to halt in 0 steps), and every `O(n^k)` bound is dominated by a `Polynomial ℕ`.
- **`haltList` requires clearing all non-output stacks and resetting `var := initialState`:**
  This adds at most linear overhead (`O(|x| + T)`), so it does **not** alter `P` or `NP`. However, it has a major structural consequence for `IsPolyTimeVerifier` (see Counterexample 1 below).

---

## Counterexamples for Each Nearby Bug or Failure Mode

Each counterexample below exhibits a concrete failure mode that `PNP.lean` either avoids (and must never regress into) or must guard against before stating `P ≠ NP`.

### Problem 1 — Changing the verifier time bound from `q.eval (|x| + |w|)` to `q.eval |x|` collapses `NP` to `∅` (Machine-checked in Lean 4.37.1)

- **Question:** Textbook definitions sometimes say *"the verifier runs in time polynomial in `|x|`."* What happens if we replace `TM2ComputableInPolyTime`'s `q.eval (|x| + |w|)` in `IsPolyTimeVerifier` with `q.eval x.length` while keeping `FinTM2` and `encodingProd`?
- **Counterexample (proved in Lean 4.37.1 against Mathlib's `FinTM2`):**
  For **every** `R : List Bool × List Bool → Bool`, **every** `aux : TM2ComputableAux (Bool ⊕ Bool) Bool`, and **every** `q : Polynomial ℕ`:
  1. `|Bool ⊕ Bool| = 4 ≠ 2 = |Bool|` forces `aux.tm.k₀ ≠ aux.tm.k₁`.
  2. By `haltList`, at halting stack `k₀` must have length `0`.
  3. Let `C := sup_{l ∈ Λ} popCount k₀ (m l)` (the maximum number of `pop k₀` instructions in any single step). Every `n` steps reduce `(stk k₀).length` by at most `n * C`.
  4. On input `p = ([], List.replicate (q.eval 0 * C + 1) false)`, stack `k₀` initially has length `q.eval 0 * C + 1`, so halting in `≤ q.eval 0` steps leaves at least `1` symbol on `k₀` — contradiction!
- **Verdict:** Therefore `IsPolyTimeVerifier` **must** bound runtime in `|x| + |w|` under `FinTM2`, and Copilot's choice of `TM2ComputableInPolyTime` on `encodingProd` is both sound and forced by `haltList`.

### Problem 2 — Stating `P ≠ NP` without proving `P ⊆ NP` can make `P ≠ NP` vacuously true for the wrong reason

- **Counterexample:** Take the broken verifier from Problem 1 (`NP_broken = ∅`) together with `P` as in `PNP.lean` (nonempty, since `emptyLanguage ∈ P`). Then `P ≠ NP_broken` is **trivially provable** in 3 lines (because `emptyLanguage ∈ P \ NP_broken`), even though `NP_broken` is completely wrong!
- **Requirement:** `P ⊆ NP` (`P_subset_NP`) and at least one concrete witness (`emptyLanguage ∈ P`, `universalLanguage ∈ NP`) MUST be proved in Lean before any `P ≠ NP` statement is written.

### Problem 3 — Omitting `w.length ≤ p.eval x.length` puts the Halting Problem (and all r.e. languages) in `NP`

- **Counterexample:** Let `L := HALT` (strings `x = ⟨M, y⟩` such that Turing machine `M` halts on `y`). Define `R (x, w) = true` iff `w` encodes a valid halting execution trace of `M` on `y`. Checking step-by-step validity of a trace `w` takes time polynomial in `|x| + |w|`, so `IsPolyTimeVerifier R` holds. Without `w.length ≤ p.eval x.length`, `HALT x = true ↔ ∃ w, R (x, w) = true` would place the undecidable language `HALT` in `NP`.
- **Verdict:** `PNP.lean` correctly includes `w.length ≤ p.eval x.length`.

### Problem 4 — Swapping quantifier order (`∀ x` before `∃ R` or `∃ p`) trivializes `NP` to all languages

- **Counterexample (swapping `∀ x` and `∃ R`):** For *any* `L : List Bool → Bool` (even uncomputable), choose `R_x := fun _ => L x`. Each `R_x` is constant (`true` or `false`), hence in `IsPolyTimeVerifier`, so every language would be in `NP`.
- **Counterexample (swapping `∀ x` and `∃ p`):** For `L := HALT` and the trace verifier `R` from Problem 3, for each `x` pick the constant polynomial `p_x := |trace(x)|` if `x ∈ HALT` and `p_x := 0` otherwise. Again `HALT ∈ NP`.
- **Verdict:** `PNP.lean` correctly places both `∃ p` and `∃ R` outside `∀ x`.

### Problem 5 — `PNP.lean`'s current examples do not witness non-vacuity of `P` or `NP`

- **Issue:** Lines 67–75 of `PNP.lean` only check `rfl` on `emptyLanguage`, `universalLanguage`, and `alwaysAcceptVerifier`. If someone replaced `TM2ComputableInPolyTime` by `Empty`, all three `example`s in `PNP.lean` would still compile!
- **Constructive fix (verified in Lean 4.37.1):** `p-np-models.md` (lines 55–57) notes that draining the input stack is still open. In fact, `emptyLanguage_mem_P` is a ~25-line proof using a 1-stack, 1-label, 2-state `FinTM2` with `time := Polynomial.X + 1`:
  ```lean
  def constFalseTM : FinTM2 where
    K := Unit; k₀ := (); k₁ := (); Γ _ := Bool
    Λ := Unit; main := (); σ := Bool; initialState := false
    m _ := pop () (fun _ o => o.isSome)
      (branch id (goto (fun _ => ())) (push () (fun _ => false) halt))
  ```
  Each non-empty pop sets `var := true` and loops (`1` step per bit); on `[]`, `o.isSome = false = initialState`, so it pushes `false` and halts in `l.length + 1` steps. The exact same drain loop with `K := Bool` (`k₀ = false` with `Γ false = Bool ⊕ Bool`, `k₁ = true` with `Γ true = Bool`) proves `universalLanguage_mem_NP` (with `p = 0` and `time := Polynomial.X + 1`). And `PolyTimeManyOneReduces A A` is 2 lines from `Turing.idComputableInPolyTime`.

---

## Minor Discrepancies and Cleanup Suggestions for `work/4047-pnpc`

1. **Header comment vs pair encoding (`PNP.lean` line 8 vs `p-np-models.md` lines 21–24, 39–41):** `PNP.lean` says *"following the formal-conjectures model"* without noting that Formal Conjectures uses a binary pair encoding of length `6|x| + 3|w| + 1`, whereas `PNP.lean` uses Mathlib's 4-symbol `encodingProd` of length `|x| + |w|`. Note this distinction in the docstring of `IsPolyTimeVerifier`.
2. **`p-np-models.md` line 42 vs `PNP.lean` lines 55–58:** `p-np-models.md` writes `A x = B (f x)`; `PNP.lean` writes `A x = true ↔ B (f x) = true`. These are equivalent for `Bool`, so no error, just minor wording alignment.
3. **Namespace (`PNP.lean` line 18):** `namespace ComplexityTheoryDraft` should move to `namespace LeanBoard.Drafts.PNP` (matching `LeanBoard.Drafts.NS2D` / `LeanBoard.Drafts.NS3D`) when integrated.
4. **Next milestones (P2):** Prove `emptyLanguage_mem_P`, `universalLanguage_mem_NP`, `PolyTimeManyOneReduces.refl`, and `P_subset_NP` (building a 2-stack verifier that extracts `Sum.inl` bits, drains `Sum.inr` bits, and simulates the `P` decider). Also add a concrete `L ∈ P` that depends on its input (e.g. `fun x => x.headD false`, checking the first bit) as a non-constant witness.
