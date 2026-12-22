import LeanBoard.Proofs.SmoothExtension.Borel
import LeanBoard.Proofs.SmoothExtension.Glue

/-!
# A smooth function whose derivatives all converge at the end extends smoothly

Borel's lemma gives a smooth function whose derivatives at `a` are the limits. It continues `f` after `a`.
-/

open Filter Topology ContDiff Set

namespace SmoothExtension

/-- Let `f` be smooth before `a`, with values in a complete space, and let every derivative of `f` converge as `x`
tends to `a` from below. Then some function that is smooth on the whole line equals `f` before `a`. -/
theorem smooth_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F} {a : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Iio a)) (h : ∀ k : ℕ, ∃ l, Tendsto (iteratedDeriv k f) (𝓝[<] a) (𝓝 l)) :
    ∃ g : ℝ → F, ContDiff ℝ ∞ g ∧ EqOn g f (Iio a) := by
  choose l hl using h
  obtain ⟨b, hb, hbl⟩ := borel l
  have hs : ContDiff ℝ ∞ fun x => b (x - a) := hb.comp (contDiff_id.sub contDiff_const)
  refine ⟨_, contDiff_glue hf hs fun k => ?_, fun x hx => if_pos hx⟩
  rw [iteratedDeriv_comp_sub_const]
  simpa [hbl k] using hl k

end SmoothExtension
