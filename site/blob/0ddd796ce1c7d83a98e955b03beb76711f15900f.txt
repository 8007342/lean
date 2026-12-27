import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Hidden squares of any size in Euclid's orchard

Stand at the origin `(0, 0)` looking across the positive integer grid `(x, y)` with `x, y ≥ 1`.
A tree at `(x, y)` is *blocked from the origin* if another integer tree `(a, b)` with
`0 < a < x` and `0 < b < y` sits strictly closer on the same ray from `(0, 0)`, i.e.
`a * y = b * x` (equivalently `∃ t ∈ (0, 1), (t * x, t * y) = (a, b)`).

This file proves:
1. `blocked_iff_exists_ratio`: the cross-product definition matches the real ray formulation.
2. `blocked_iff_one_lt_gcd`: `(x, y)` is blocked from the origin if and only if `1 < Nat.gcd x y`.
3. `exists_hidden_square`: for every `k : ℕ`, there exists a `k × k` square in the positive
   quadrant in which every single tree is blocked from the origin.

The proof picks `k²` distinct primes, forms the product of each row's primes and each column's
primes (both families pairwise coprime), and applies the Chinese Remainder Theorem twice so that
the `(i, j)`-th tree `(x + i, y + j)` is divisible by the `(i, j)`-th prime in both coordinates.

Prior art note (27 December 2026): this exact hidden-squares theorem was not found in Mathlib
(`Mathlib/Analysis/Convex/Visible.lean` treats convex/affine visibility, not integer lattice
`gcd`), `TauCetiProject/TauCeti` (`0866f4c`), `google-deepmind/formal-conjectures` (`43e3765`),
`ChironTheCentaur/formal-conjectures-proofs` (`3ebbe22`), or the file-name list of
`lefttosolve2/open-math-agents` (`0c8db0c`). It is distinct from Pólya's orchard problem (where
trees have positive trunk radius). See `research/lean/flow-candidates.md`.
-/

namespace LeanBoard.Orchard

/-- A tree at `(x, y)` is blocked from the origin `(0, 0)` if some integer tree `(a, b)` with
`0 < a < x` and `0 < b < y` lies on the same ray from the origin (`a / x = b / y`). -/
def BlockedFromOrigin (x y : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a < x ∧ 0 < b ∧ b < y ∧ a * y = b * x

/-- `BlockedFromOrigin x y` is equivalent to having a real `t` with `0 < t < 1` such that
`(t * x, t * y)` is a positive integer lattice point `(a, b)`. -/
theorem blocked_iff_exists_ratio {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    BlockedFromOrigin x y ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ a b : ℕ, (a : ℝ) = t * x ∧ (b : ℝ) = t * y := by
  have hxR : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hyR : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  constructor
  · rintro ⟨a, b, ha, hax, hb, hby, heq⟩
    refine ⟨(a : ℝ) / x, div_pos (Nat.cast_pos.mpr ha) hxR, (div_lt_one hxR).mpr (by exact_mod_cast hax),
      a, b, ?_, ?_⟩
    · field_simp
    · have heqR : (a : ℝ) * y = (b : ℝ) * x := by exact_mod_cast heq
      field_simp
      linarith
  · rintro ⟨t, ht0, ht1, a, b, hta, htb⟩
    have haR : (0 : ℝ) < a := by rw [hta]; exact mul_pos ht0 hxR
    have hbR : (0 : ℝ) < b := by rw [htb]; exact mul_pos ht0 hyR
    have haxR : (a : ℝ) < x := by rw [hta]; nlinarith
    have hbyR : (b : ℝ) < y := by rw [htb]; nlinarith
    refine ⟨a, b, Nat.cast_pos.mp haR, by exact_mod_cast haxR, Nat.cast_pos.mp hbR,
      by exact_mod_cast hbyR, ?_⟩
    have : (a : ℝ) * y = (b : ℝ) * x := by rw [hta, htb]; ring
    exact_mod_cast this

/-- A tree `(x, y)` in the positive quadrant is blocked from the origin iff `gcd x y > 1`. -/
theorem blocked_iff_one_lt_gcd {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    BlockedFromOrigin x y ↔ 1 < Nat.gcd x y := by
  constructor
  · rintro ⟨a, b, ha, hax, -, -, heq⟩
    by_contra hle
    have hcop : Nat.Coprime x y := by
      have hpos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx
      exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
    have hxdvd : x ∣ a := hcop.dvd_of_dvd_mul_right ⟨b, by linarith⟩
    exact absurd (Nat.le_of_dvd ha hxdvd) (not_le_of_gt hax)
  · intro hg
    set g := Nat.gcd x y
    have hgpos : 0 < g := by omega
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left x y
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_right x y
    have hapos : 0 < a := Nat.pos_of_mul_pos_left (ha ▸ hx)
    have hbpos : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hy)
    have hax : a < x := by
      have : 1 * a < g * a := Nat.mul_lt_mul_of_pos_right hg hapos
      linarith [ha]
    have hby : b < y := by
      have : 1 * b < g * b := Nat.mul_lt_mul_of_pos_right hg hbpos
      linarith [hb]
    refine ⟨a, b, hapos, hax, hbpos, hby, ?_⟩
    calc
      a * y = a * (g * b) := by rw [hb]
      _ = b * (g * a) := by ring
      _ = b * x := by rw [← ha]

/-- Any common prime factor of two positive coordinates blocks the tree from the origin. -/
theorem blocked_of_prime_dvd {p x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hpx : p ∣ x) (hpy : p ∣ y) : BlockedFromOrigin x y := by
  rw [blocked_iff_one_lt_gcd hx hy]
  have hpd : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx hpy
  have hle : p ≤ Nat.gcd x y := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx) hpd
  exact lt_of_lt_of_le hp.one_lt hle

/-- Iterated Chinese Remainder Theorem: for pairwise coprime positive moduli `m 0, …, m (n-1)`,
there exists a positive natural number `x` such that `m i ∣ x + i` for every `i < n`. -/
private theorem exists_pos_dvd_add {n : ℕ} (m : ℕ → ℕ)
    (hm : ∀ i < n, 0 < m i)
    (hcop : ∀ i < n, ∀ j < n, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ x : ℕ, 0 < x ∧ ∀ i < n, m i ∣ x + i := by
  induction n with
  | zero => exact ⟨1, by omega, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨x₀, -, hx₀⟩ := ih (fun i hi => hm i (Nat.lt_succ_of_lt hi))
      (fun i hi j hj hij => hcop i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij)
    set M := ∏ i ∈ Finset.range n, m i
    have hMpos : 0 < M := Finset.prod_pos fun i hi => hm i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    have hmnpos : 0 < m n := hm n (Nat.lt_succ_self n)
    have hcop_Mn : Nat.Coprime M (m n) :=
      Nat.Coprime.prod_left fun i hi =>
        hcop i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)) n (Nat.lt_succ_self n)
          (Nat.ne_of_lt (Finset.mem_range.mp hi))
    let r := m n - n % m n
    let cr := Nat.chineseRemainder hcop_Mn x₀ r
    refine ⟨cr.val + M * m n, ?_, ?_⟩
    · positivity
    · intro i hi
      by_cases hin : i = n
      · subst i
        have hmod : cr.val ≡ r [MOD m n] := cr.property.2
        have hsum : (cr.val + M * m n) + n ≡ 0 [MOD m n] := by
          have h1 : cr.val + M * m n ≡ cr.val [MOD m n] := by
            rw [Nat.ModEq]
            simp [Nat.add_mul_mod_self_right]
          have h2 : (cr.val + M * m n) + n ≡ r + n [MOD m n] := (h1.trans hmod).add_right n
          have h3 : r + n ≡ 0 [MOD m n] := by
            rw [Nat.ModEq]
            have hlt : n % m n < m n := Nat.mod_lt n hmnpos
            have : (m n - n % m n + n) % m n = 0 := by
              calc
                (m n - n % m n + n) % m n
                    = ((m n - n % m n) % m n + n % m n) % m n := Nat.add_mod _ _ _
                _ = ((m n - n % m n) % m n + (n % m n) % m n) % m n := by rw [Nat.mod_mod]
                _ = (m n - n % m n + n % m n) % m n := (Nat.add_mod _ _ _).symm
                _ = m n % m n := by rw [Nat.sub_add_cancel (Nat.le_of_lt hlt)]
                _ = 0 := Nat.mod_self _
            simpa [r] using this
          exact h2.trans h3
        exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hsum)
      · have hlt : i < n := by omega
        have hdvdM : m i ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_range.mpr hlt)
        have hmod : cr.val ≡ x₀ [MOD m i] := cr.property.1.of_dvd hdvdM
        have h1 : cr.val + M * m n ≡ cr.val [MOD m i] := by
          have : m i ∣ M * m n := dvd_mul_of_dvd_left hdvdM (m n)
          rw [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd this, add_zero, Nat.mod_mod]
        have h2 : (cr.val + M * m n) + i ≡ x₀ + i [MOD m i] := (h1.trans hmod).add_right i
        have h3 : x₀ + i ≡ 0 [MOD m i] := by
          rw [Nat.ModEq]
          simp [Nat.mod_eq_zero_of_dvd (hx₀ i hlt)]
        exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h2.trans h3)

/-- Helper: distinct prime indices give distinct primes. -/
private theorem nth_prime_coprime {a b : ℕ} (hab : a ≠ b) :
    Nat.Coprime (Nat.nth Nat.Prime a) (Nat.nth Nat.Prime b) := by
  have hpa : (Nat.nth Nat.Prime a).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime a
  have hpb : (Nat.nth Nat.Prime b).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime b
  have hne : Nat.nth Nat.Prime a ≠ Nat.nth Nat.Prime b := fun h =>
    hab (Nat.nth_injective Nat.infinite_setOfPred_prime h)
  exact (Nat.coprime_primes hpa hpb).mpr hne

/-- **Hidden squares in Euclid's orchard.** For every `k : ℕ`, there is a `k × k` square of
positive lattice points `(x + i, y + j)` (`i, j < k`) none of which can be seen from the origin. -/
theorem exists_hidden_square (k : ℕ) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ ∀ i < k, ∀ j < k, BlockedFromOrigin (x + i) (y + j) := by
  let p : ℕ → ℕ → ℕ := fun i j => Nat.nth Nat.Prime (i * k + j)
  have hp_prime : ∀ i j, (p i j).Prime := fun i j =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i * k + j)
  have hp_cop : ∀ i₁ < k, ∀ j₁ < k, ∀ i₂ < k, ∀ j₂ < k,
      (i₁ ≠ i₂ ∨ j₁ ≠ j₂) → Nat.Coprime (p i₁ j₁) (p i₂ j₂) := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hne
    apply nth_prime_coprime
    intro heq
    have : i₁ = i₂ ∧ j₁ = j₂ := by
      have hq : i₁ * k + j₁ = i₂ * k + j₂ := heq
      constructor
      · by_contra h
        rcases lt_or_gt_of_ne h with hlt | hgt
        · have : (i₁ + 1) * k ≤ i₂ * k := Nat.mul_le_mul_right k hlt
          nlinarith
        · have : (i₂ + 1) * k ≤ i₁ * k := Nat.mul_le_mul_right k hgt
          nlinarith
      · have hi : i₁ = i₂ := by
          by_contra h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have : (i₁ + 1) * k ≤ i₂ * k := Nat.mul_le_mul_right k hlt
            nlinarith
          · have : (i₂ + 1) * k ≤ i₁ * k := Nat.mul_le_mul_right k hgt
            nlinarith
        subst hi; omega
    rcases hne with h | h <;> [exact h this.1; exact h this.2]
  let rowProd : ℕ → ℕ := fun i => ∏ j ∈ Finset.range k, p i j
  let colProd : ℕ → ℕ := fun j => ∏ i ∈ Finset.range k, p i j
  have hrow_pos : ∀ i < k, 0 < rowProd i := fun i _ =>
    Finset.prod_pos fun j _ => (hp_prime i j).pos
  have hcol_pos : ∀ j < k, 0 < colProd j := fun j _ =>
    Finset.prod_pos fun i _ => (hp_prime i j).pos
  have hrow_cop : ∀ i₁ < k, ∀ i₂ < k, i₁ ≠ i₂ → Nat.Coprime (rowProd i₁) (rowProd i₂) := by
    intro i₁ hi₁ i₂ hi₂ hne
    exact Nat.Coprime.prod_left fun j₁ hj₁ =>
      Nat.Coprime.prod_right fun j₂ hj₂ =>
        hp_cop i₁ hi₁ j₁ (Finset.mem_range.mp hj₁) i₂ hi₂ j₂ (Finset.mem_range.mp hj₂) (Or.inl hne)
  have hcol_cop : ∀ j₁ < k, ∀ j₂ < k, j₁ ≠ j₂ → Nat.Coprime (colProd j₁) (colProd j₂) := by
    intro j₁ hj₁ j₂ hj₂ hne
    exact Nat.Coprime.prod_left fun i₁ hi₁ =>
      Nat.Coprime.prod_right fun i₂ hi₂ =>
        hp_cop i₁ (Finset.mem_range.mp hi₁) j₁ hj₁ i₂ (Finset.mem_range.mp hi₂) j₂ hj₂ (Or.inr hne)
  obtain ⟨x, hxpos, hx⟩ := exists_pos_dvd_add rowProd hrow_pos hrow_cop
  obtain ⟨y, hypos, hy⟩ := exists_pos_dvd_add colProd hcol_pos hcol_cop
  refine ⟨x, y, hxpos, hypos, fun i hi j hj => ?_⟩
  have hpx : p i j ∣ x + i :=
    (Finset.dvd_prod_of_mem (fun j => p i j) (Finset.mem_range.mpr hj)).trans (hx i hi)
  have hpy : p i j ∣ y + j :=
    (Finset.dvd_prod_of_mem (fun i => p i j) (Finset.mem_range.mpr hi)).trans (hy j hj)
  exact blocked_of_prime_dvd (hp_prime i j) (by omega) (by omega) hpx hpy

end LeanBoard.Orchard
