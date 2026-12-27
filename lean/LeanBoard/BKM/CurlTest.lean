import LeanBoard.BKM.LogBound

/-!
# Tests of the definition of the vorticity

A rigid rotation with the axis `a` has the vorticity `2a`, for every axis; this fixes all signs and the order of the
coordinates. The flow along a gradient has none.
-/

open Set ClayNavierStokes
open scoped ContDiff

namespace LeanBoard.BKM.CurlTest

/-- The rigid rotation `x ↦ a × x`. -/
noncomputable def rotation (a : Space 3) (x : Space 3) : Space 3 :=
  !₂[a 1 * x 2 - a 2 * x 1, a 2 * x 0 - a 0 * x 2, a 0 * x 1 - a 1 * x 0]

private lemma D_pair (α β : ℝ) (j k i : Fin 3) (x : Space 3) :
    D i (fun x : Space 3 => α * x j - β * x k) x = α * (if j = i then 1 else 0) - β * (if k = i then 1 else 0) := by
  change fderiv ℝ (⇑(α • (EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ) - β • (EuclideanSpace.proj k : Space 3 →L[ℝ] ℝ))) x
    (EuclideanSpace.single i 1) = _
  rw [ContinuousLinearMap.fderiv]
  simp [Pi.single_apply]

/-- A rigid rotation spins about its own axis, with twice the speed of rotation. -/
theorem curl_rotation (a x : Space 3) : curl (rotation a) x = (2 : ℝ) • a := by
  have hs : ContDiff ℝ ∞ (rotation a) := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [rotation] <;> fun_prop
  obtain ⟨h0, h1, h2⟩ := curl_apply hs x
  have r0 : (fun y => rotation a y 0) = fun y => a 1 * y 2 - a 2 * y 1 := rfl
  have r1 : (fun y => rotation a y 1) = fun y => a 2 * y 0 - a 0 * y 2 := rfl
  have r2 : (fun y => rotation a y 2) = fun y => a 0 * y 1 - a 1 * y 0 := rfl
  rw [r2, r1] at h0
  rw [r0, r2] at h1
  rw [r1, r0] at h2
  simp only [D_pair] at h0 h1 h2
  ext i
  fin_cases i
  · refine h0.trans ?_
    simp
    ring
  · refine h1.trans ?_
    simp
    ring
  · refine h2.trans ?_
    simp
    ring

/-- The flow along a gradient does not spin. -/
theorem curl_gradient {g : Space 3 → ℝ} (hg : ContDiff ℝ ∞ g) (x : Space 3) : curl (gradient g) x = 0 := by
  obtain ⟨h0, h1, h2⟩ := curl_apply (gradient_contDiff hg) x
  have e : ∀ a, (fun y => gradient g y a) = D a g := fun a => funext fun y => gradient_apply g y a
  simp only [e] at h0 h1 h2
  ext i
  fin_cases i
  · exact h0.trans (by rw [D_comm hg 1 2]; exact sub_self _)
  · exact h1.trans (by rw [D_comm hg 2 0]; exact sub_self _)
  · exact h2.trans (by rw [D_comm hg 0 1]; exact sub_self _)

end LeanBoard.BKM.CurlTest
