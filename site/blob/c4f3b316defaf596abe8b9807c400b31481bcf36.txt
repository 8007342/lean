import Mathlib

open Filter Topology

namespace Mertens

/-- If `g` changes by at most `ε a` after `a`, and `ε` tends to 0, then `g` has a limit `M` with error at most `ε`. -/
theorem exists_limit_of_tail_le {g ε : ℝ → ℝ} (h : ∀ a b, 2 ≤ a → a ≤ b → |g b - g a| ≤ ε a)
    (hε : Tendsto ε atTop (𝓝 0)) : ∃ M, ∀ a, 2 ≤ a → |g a - M| ≤ ε a := by
  have hmax : Tendsto (fun t : ℝ => max 2 t) atTop atTop := tendsto_atTop_mono (fun t => le_max_right 2 t) tendsto_id
  have hc : CauchySeq fun t : ℝ => g (max 2 t) := by
    refine cauchySeq_of_le_tendsto_0' (fun t => ε (max 2 t)) (fun s t hst => ?_) (hε.comp hmax)
    rw [dist_comm, Real.dist_eq]
    exact h _ _ (le_max_left _ _) (max_le_max le_rfl hst)
  obtain ⟨M, hM⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨M, fun a ha => ?_⟩
  have hl : Tendsto (fun t : ℝ => |g a - g (max 2 t)|) atTop (𝓝 |g a - M|) := (tendsto_const_nhds.sub hM).abs
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop a] with t ht
  rw [max_eq_right (ha.trans ht), abs_sub_comm]
  exact h a t ha ht

end Mertens
