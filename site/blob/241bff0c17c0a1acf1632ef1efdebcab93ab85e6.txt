import LeanBoard.Defs.Bricks
import Mathlib

/-!
# A box filled with harmonic bricks is a multiple of the brick

The idea is an old one. Let `m` divide many sides of the brick, but only few sides of the box. Give each cell a
weight, a power of a complex number `ζ` with `ζ ^ m = 1`. The exponent is the sum of the positions in those directions
in which `m` does not divide the side of the box. Every brick then has a side in one of these directions that is a
multiple of `m`, so its weights add up to 0. But the weights of the whole box do not add up to 0. So the box is not
filled.

* `count_le`: for every `m`, at least as many sides of the box as sides of the brick are multiples of `m`.
* `multiple_of_fills`: for harmonic bricks this is enough to match the sides, by Hall's marriage theorem.
-/

open Bricks Finset

namespace LeanBoard.Bricks

variable {n : ℕ}

/-- The cells of the box. -/
def box (A : Fin n → ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun i => range (A i)

lemma mem_box {A x : Fin n → ℕ} : x ∈ box A ↔ ∀ i, x i < A i := by simp [box, Fintype.mem_piFinset]

/-- The cells of a brick that begins at `p` and has the length `s i` in the direction `i`. -/
def cells (p s : Fin n → ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun i => Ico (p i) (p i + s i)

lemma mem_cells {p s x : Fin n → ℕ} : x ∈ cells p s ↔ ∀ i, p i ≤ x i ∧ x i < p i + s i := by
  simp [cells, Fintype.mem_piFinset]

lemma isBrick_iff {a : Fin n → ℕ} {B : Finset (Fin n → ℕ)} :
    IsBrick a B ↔ ∃ (σ : Equiv.Perm (Fin n)) (p : Fin n → ℕ), B = cells p (a ∘ σ) := by
  refine exists_congr fun σ => exists_congr fun p => ?_
  rw [Finset.ext_iff]
  exact forall_congr' fun x => by rw [mem_cells]; rfl

/-- What is added up over the box is added up brick by brick. -/
lemma sum_box {A : Fin n → ℕ} {T : Finset (Finset (Fin n → ℕ))} (h2 : ∀ B ∈ T, ∀ x ∈ B, ∀ i, x i < A i)
    (h3 : ∀ x, (∀ i, x i < A i) → ∃! B, B ∈ T ∧ x ∈ B) (w : (Fin n → ℕ) → ℂ) :
    ∑ x ∈ box A, w x = ∑ B ∈ T, ∑ x ∈ B, w x := by
  have e : box A = T.biUnion id := by
    ext x
    rw [mem_box, mem_biUnion]
    exact ⟨fun h => (h3 x h).exists, fun ⟨B, hB, hx⟩ => h2 B hB x hx⟩
  rw [e, sum_biUnion]
  · rfl
  · intro B hB C hC hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    exact (h3 x (h2 B hB x hx)).unique ⟨hB, hx⟩ ⟨hC, hx'⟩

/-- **For every `m`, at least as many sides of the box as sides of the brick are multiples of `m`.** -/
theorem count_le {a A : Fin n → ℕ} (hA : ∀ i, 0 < A i) (h : Fills a A) {m : ℕ} (hm : 0 < m) :
    #{i | m ∣ a i} ≤ #{i | m ∣ A i} := by
  classical
  by_contra! hlt
  obtain ⟨T, h1, h2, h3⟩ := h
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  let f : Fin n → ℕ → ℂ := fun i t => if m ∣ A i then 1 else ζ ^ t
  have hsum := sum_box h2 h3 fun x => ∏ i, f i (x i)
  -- every brick has the sum 0
  have hbrick : ∀ B ∈ T, ∑ x ∈ B, ∏ i, f i (x i) = 0 := by
    intro B hB
    obtain ⟨σ, p, rfl⟩ := isBrick_iff.1 (h1 B hB)
    obtain ⟨i, hi, hi'⟩ : ∃ i, m ∣ a (σ i) ∧ ¬ m ∣ A i := by
      by_contra! hc
      have e : #{i | m ∣ a (σ i)} = #{i | m ∣ a i} :=
        Finset.card_bij (fun i _ => σ i) (fun i hi => by simpa using hi) (fun i _ j _ h => σ.injective h)
          fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩
      have := Finset.card_le_card (s := ({i | m ∣ a (σ i)} : Finset (Fin n))) (t := {i | m ∣ A i}) fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact hc i hi
      omega
    rw [cells, ← Finset.prod_univ_sum (fun i => Ico (p i) (p i + (a ∘ σ) i)) f]
    refine Finset.prod_eq_zero (mem_univ i) ?_
    have h4 : ζ ≠ 1 := by
      intro h5
      have h6 := hζ.dvd_of_pow_eq_one 1 (by rw [h5, one_pow])
      rw [Nat.dvd_one] at h6
      exact hi' (h6 ▸ one_dvd _)
    have h5 : ∑ t ∈ range (a (σ i)), ζ ^ t = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 h4)
      rw [mul_geom_sum, (hζ.pow_eq_one_iff_dvd _).2 hi, sub_self]
    simp only [f, hi', ↓reduceIte, Function.comp]
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp only [pow_add]
    rw [← Finset.mul_sum, h5, mul_zero]
  rw [Finset.sum_eq_zero hbrick, box, ← Finset.prod_univ_sum (fun i => range (A i)) f, Finset.prod_eq_zero_iff] at hsum
  -- but the box has not
  obtain ⟨i, -, hi⟩ := hsum
  by_cases hd : m ∣ A i
  · simp only [f, hd, ↓reduceIte, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hi
    exact (hA i).ne' hi
  · simp only [f, hd, ↓reduceIte] at hi
    have h5 := mul_geom_sum ζ (A i)
    rw [hi, mul_zero] at h5
    exact hd ((hζ.pow_eq_one_iff_dvd _).1 (sub_eq_zero.1 h5.symm))

/-- **A box filled with harmonic bricks is a multiple of the brick.** -/
theorem multiple_of_fills {a A : Fin n → ℕ} (ha : ∀ i, 0 < a i) (hA : ∀ i, 0 < A i) (hh : Harmonic a)
    (h : Fills a A) : IsMultiple a A := by
  classical
  let t : Fin n → Finset (Fin n) := fun k => {l | a k ∣ A l}
  have hall : ∀ S : Finset (Fin n), #S ≤ #(S.biUnion t) := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    · obtain ⟨k, hk, hmin⟩ := S.exists_min_image a hS
      have hd : ∀ l ∈ S, a k ∣ a l := fun l hl => (hh k l).elim id fun h' => by
        rw [Nat.le_antisymm (hmin l hl) (Nat.le_of_dvd (ha k) h')]
      calc #S ≤ #{l | a k ∣ a l} := Finset.card_le_card fun l hl => by simpa using hd l hl
        _ ≤ #(t k) := count_le hA h (ha k)
        _ ≤ #(S.biUnion t) := Finset.card_le_card (Finset.subset_biUnion_of_mem t hk)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  refine ⟨e.symm, fun i => ?_⟩
  have h1 := hft (e.symm i)
  have h2 : f (e.symm i) = i := e.apply_symm_apply i
  rw [h2] at h1
  simpa [t] using h1

end LeanBoard.Bricks
