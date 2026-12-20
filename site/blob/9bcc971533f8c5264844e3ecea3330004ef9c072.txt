import LeanBoard.Proofs.Erdos1084EasyUpperD2.SectorInner
import LeanBoard.Proofs.Erdos1084EasyUpperD2.DistOfInner
import LeanBoard.Proofs.Erdos1084EasyUpperD2.CountByOrientation
import LeanBoard.Proofs.Erdos1084EasyUpperD2.ExistsTop
import LeanBoard.Proofs.Erdos1084EasyUpperD2.FLe

/-!
# Erdős 1084, the easy upper bound in the plane

Point each unit-distance pair upwards (to the right if it is horizontal). A point has at most three
upward neighbours, one in each of three 60° sectors, and a top point has none. So there are at most
`3 * (n - 1)` pairs.
-/

namespace Erdos1084

open scoped Finset EuclideanGeometry

variable {n : ℕ}

/-- `q` is higher than `p`, or equally high and further right. -/
private def Above (p q : ℝ^ 2) : Prop := p 1 < q 1 ∨ (p 1 = q 1 ∧ p 0 < q 0)

private theorem above_total (p q : ℝ^ 2) (h : p ≠ q) : Above p q ∨ Above q p := by
  unfold Above
  rcases lt_trichotomy (p 1) (q 1) with h1 | h1 | h1
  · exact .inl (.inl h1)
  · rcases lt_trichotomy (p 0) (q 0) with h0 | h0 | h0
    · exact .inl (.inr ⟨h1, h0⟩)
    · refine absurd ?_ h
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · exact .inr (.inr ⟨h1.symm, h0⟩)
  · exact .inr (.inl h1)

private theorem coords_of_dist {p q : ℝ^ 2} (h : dist p q = 1) :
    (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = 1 := by
  rw [dist_comm, EuclideanSpace.dist_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h
  simpa [Real.dist_eq, sq_abs] using h

private theorem above_coords {p q : ℝ^ 2} (h : Above p q) :
    0 < q 1 - p 1 ∨ (q 1 - p 1 = 0 ∧ 0 < q 0 - p 0) := by
  rcases h with h | ⟨h, h'⟩
  · exact .inl (sub_pos.2 h)
  · exact .inr ⟨by rw [h, sub_self], sub_pos.2 h'⟩

open Classical in
/-- At most three upward neighbours: the sector map into `Bool × Bool` is injective and misses
`(true, false)`. -/
private theorem card_above_le_three {s : Finset (ℝ^ 2)}
    (hs : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 1 ≤ dist p q) (p : ℝ^ 2) :
    #{q ∈ s | Above p q ∧ dist p q = 1} ≤ 3 := by
  let g : ℝ^ 2 → Bool × Bool := fun q =>
    (decide (1 / 2 < q 0 - p 0), decide (-(1 / 2) < q 0 - p 0))
  let t : Finset (Bool × Bool) := {(true, true), (false, true), (false, false)}
  have ht : #t = 3 := by decide
  rw [← ht]
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro q _
    by_cases h1 : 1 / 2 < q 0 - p 0
    · have h2 : -(1 / 2) < q 0 - p 0 := by linarith
      simp only [g, t, h1, h2]; decide
    · by_cases h2 : -(1 / 2) < q 0 - p 0 <;> simp only [g, t, h1, h2] <;> decide
  · intro q hq q' hq' hg
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq hq'
    obtain ⟨hqs, hqa, hqd⟩ := hq
    obtain ⟨hqs', hqa', hqd'⟩ := hq'
    simp only [g, Prod.mk.injEq, decide_eq_decide] at hg
    by_contra hne
    exact absurd (dist_lt_one_of_inner hqd hqd' (sector_inner (coords_of_dist hqd)
      (coords_of_dist hqd') (above_coords hqa) (above_coords hqa') hg.1 hg.2))
      (not_lt.2 (hs q hqs q' hqs' hne))

/-- It is easy to check that $f_2(n) < 3n$. -/
theorem erdos_1084.variants.easy_upper_d2 (hn : n ≠ 0) : f 2 n < 3 * n := by
  classical
  have key : f 2 n ≤ (n - 1) * 3 := by
    refine f_le_of_forall fun s hcard hs => ?_
    obtain ⟨p, hp, htop⟩ := exists_top (Finset.card_pos.1 (by omega : 0 < #s))
    refine (unitDistNum_le_sum s Above above_total).trans ?_
    have h0 : #{q ∈ s | Above p q ∧ dist p q = 1} = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun q hq h => htop q hq h.1)
    rw [← Finset.add_sum_erase s _ hp, h0, zero_add, ← hcard, ← Finset.card_erase_of_mem hp]
    exact Finset.sum_le_card_nsmul _ _ 3 fun q _ => card_above_le_three hs q
  omega

end Erdos1084
