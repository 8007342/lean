import LeanBoard.Proofs.SmoothExtension.Term

open Filter Topology ContDiff

namespace SmoothExtension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Borel's lemma: any sequence is the sequence of derivatives at 0 of a smooth function. -/
theorem borel (c : ℕ → F) : ∃ b : ℝ → F, ContDiff ℝ ∞ b ∧ ∀ k, iteratedDeriv k b 0 = c k := by
  choose t ht hsmall hbdd h0 using fun n => exists_term n (c n)
  choose B hB using hbdd
  let v : ℕ → ℕ → ℝ := fun k n => if k < n then (1 / 2) ^ n else B n k
  have hv : ∀ k, Summable (v k) := by
    intro k
    refine summable_geometric_two.congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [v, hn]
  have hle : ∀ k n x, ‖iteratedFDeriv ℝ k (t n) x‖ ≤ v k n := by
    intro k n x
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simp only [v]
    split_ifs with h
    · exact hsmall n k h x
    · exact hB n k x
  refine ⟨fun x => ∑' n, t n x, contDiff_tsum (N := ⊤) ht (fun k _ => hv k) fun k n x _ => hle k n x, fun k => ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_tsum_apply (N := ⊤) ht (fun k _ => hv k) (fun k n x _ => hle k n x)
    le_top, tsum_eq_single k, ← iteratedDeriv_eq_iteratedFDeriv, h0, if_pos rfl]
  intro n hn
  rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, h0, if_neg (Ne.symm hn), norm_zero]

end SmoothExtension
