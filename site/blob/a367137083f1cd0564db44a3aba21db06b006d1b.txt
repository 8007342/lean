import LeanBoard.HeightIndep.SpinBound
import LeanBoard.BKM.Local
import LeanBoard.NS3D.Continuation

/-!
# `D5`: global smooth periodic 3D flows from height-independent data (`ν ≥ 0`)

For every viscosity `nu ≥ 0` (covering both 3D Navier–Stokes `nu > 0` and 3D Euler `nu = 0`) and every
smooth, divergence-free, 1-periodic 3D initial velocity `u₀` that does not depend on the height coordinate `x 2`,
there exists a global smooth periodic solution `(v, p)` on `[0, ∞)` with zero forcing.

The proof combines:
- `D4` (`third_uniform_bound`): an `S`-independent bound `B` on `third (v · t)` for all `0 < S ≤ T`,
- `BKM.local_of_third`: a uniform local existence time `τ > 0` depending only on `‖u₀‖²_{L²} + B`,
- `NS3D.glue_restart`: finitely many restarts reach every `T > 0`, and uniqueness patches `[0, n + 1]` into `[0, ∞)`.

Known mathematics (2.5D / translation-invariant 3D Navier–Stokes and Euler regularity).
Plan: `plan/ns-after-bkm.md` (Section 6, Candidate (d)).
-/

open MeasureTheory Set Filter Topology ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM
open scoped ContDiff Laplacian

namespace LeanBoard.HeightIndep

/-- A height-independent smooth periodic start has a smooth periodic 3D solution on every `[0, T]` (`0 ≤ nu`). -/
theorem every_time_heightIndep {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T)
    {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) (hhi : IsHeightIndep u₀) :
    ∃ v p, NSOn nu (Icc 0 T) v p ∧ ∀ x, v x 0 = u₀ x := by
  obtain ⟨B, hB0, hB⟩ := third_uniform_bound hnu hT hu₀ hhi
  obtain ⟨τ, hτ, hloc⟩ := local_of_third ((∫ x in box 3, ‖u₀ x‖ ^ 2) + B)
  have key : ∀ n : ℕ, ∃ S, 0 < S ∧ S ≤ T ∧ min T ((n + 1) * (τ / 2)) ≤ S ∧
      ∃ v p, NSOn nu (Icc 0 S) v p ∧ ∀ x, v x 0 = u₀ x := by
    intro n
    induction n with
    | zero =>
      obtain ⟨v, p, h⟩ := hloc nu u₀ hnu hu₀ (add_le_add le_rfl hB0)
      have hm : 0 < min T (τ / 2) := lt_min hT (by linarith)
      exact ⟨min T (τ / 2), hm, min_le_left _ _, by simp, v, p,
        h.nsOn.mono (uniqueDiffOn_Icc hm) (Icc_subset_Icc_right ((min_le_right _ _).trans (by linarith))),
        h.initial_condition⟩
    | succ n ih =>
      obtain ⟨S, hS, hST, hle, v, p, h, h0⟩ := ih
      have ht₀ : max 0 (S - τ / 2) ∈ Ico 0 S := ⟨le_max_left _ _, max_lt hS (by linarith)⟩
      have hle2 : S + τ / 2 ≤ max 0 (S - τ / 2) + τ := by linarith [le_max_right 0 (S - τ / 2)]
      have hlt : S < max 0 (S - τ / 2) + τ := by linarith
      have hs : HalfOpenNavierStokesPeriodic nu S u₀ v p :=
        (h.mono (uniqueDiffOn_Ico 0 S) Ico_subset_Icc_self).toHalfOpen h0
      have hE : (∫ x in box 3, ‖v x (max 0 (S - τ / 2))‖ ^ 2) ≤ ∫ x in box 3, ‖u₀ x‖ ^ 2 :=
        halfOpen_energy_le hnu hs ht₀
      have h3 : third (v · (max 0 (S - τ / 2))) ≤ B :=
        hB S hS hST v p h h0 _ (Ico_subset_Icc_self ht₀)
      obtain ⟨w, q, hw⟩ := hloc nu _ hnu (halfOpen_slice hs ht₀) (add_le_add hE h3)
      obtain ⟨v', p', h1, -⟩ := glue_restart hnu ht₀ hlt hs hw
      have hm : 0 < min T (S + τ / 2) := lt_min hT (by linarith)
      refine ⟨min T (S + τ / 2), hm, min_le_left _ _, le_min (min_le_left _ _) ?_, v', p',
        h1.nsOn.mono (uniqueDiffOn_Icc hm) (Icc_subset_Icc_right ((min_le_right _ _).trans hle2)),
        h1.initial_condition⟩
      push_cast
      rcases min_le_iff.1 hle with h4 | h4
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (T / (τ / 2))
  obtain ⟨S, hS, hST, hle, v, p, h, h0⟩ := key n
  have h1 : T ≤ (n + 1) * (τ / 2) := by
    rw [div_le_iff₀ (by linarith)] at hn
    linarith
  rw [min_eq_left h1] at hle
  exact ⟨v, p, le_antisymm hST hle ▸ h, h0⟩

/-- Solutions on every `[0, T]` patch into one global smooth periodic 3D solution on `[0, ∞)` (`0 ≤ nu`). -/
theorem global_of_every_time3 {nu : ℝ} (hnu : 0 ≤ nu) {u₀ : Space 3 → Space 3}
    (h : ∀ T : ℝ, 0 < T → ∃ v p, NSOn nu (Icc 0 T) v p ∧ ∀ x, v x 0 = u₀ x) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  choose V P hns hV0 using fun n : ℕ => h ((n : ℝ) + 1) (by positivity)
  have hsub : ∀ m n : ℕ, m ≤ n → NSOn nu (Icc 0 ((m : ℝ) + 1)) (V n) (P n) := fun m n hmn =>
    (hns n).mono (uniqueDiffOn_Icc (by positivity)) (Icc_subset_Icc_right (by exact_mod_cast Nat.succ_le_succ hmn))
  have hv : ∀ m n : ℕ, m ≤ n → ∀ s ∈ Icc (0 : ℝ) (m + 1), ∀ x, V m x s = V n x s := fun m n hmn =>
    (hns m).unique hnu (by positivity) (hsub m n hmn) fun x => (hV0 m x).trans (hV0 n x).symm
  let v : Space 3 → ℝ → Space 3 := fun x t => V ⌊t⌋₊ x t
  let p : Space 3 → ℝ → ℝ := fun x t => P ⌊t⌋₊ x t - P ⌊t⌋₊ 0 t
  have hon : NSOn nu (Ici 0) v p := fun t ht => by
    have hfl : ∀ s ∈ Iio ((⌊t⌋₊ : ℝ) + 1), 0 ≤ s → ⌊s⌋₊ ≤ ⌊t⌋₊ := fun s hs h0 =>
      Nat.lt_succ_iff.1 ((Nat.floor_lt h0).2 (by exact_mod_cast hs))
    have hmem : ∀ s : ℝ, 0 ≤ s → s ∈ Icc (0 : ℝ) ((⌊s⌋₊ : ℝ) + 1) := fun s h0 => ⟨h0, (Nat.lt_floor_add_one s).le⟩
    exact ((hns ⌊t⌋₊).normalize t (hmem t ht)).congr isOpen_Iio (Nat.lt_floor_add_one t) (hmem t ht)
      (fun s hs => ⟨fun h => h.1, fun h => ⟨h, le_of_lt hs⟩⟩)
      (fun s hs hsJ x => hv _ _ (hfl s hs hsJ.1) s (hmem s hsJ.1) x)
      fun s hs hsJ x => (hns _).pressure_eq (hsub _ _ (hfl s hs hsJ.1)) (hv _ _ (hfl s hs hsJ.1)) (hmem s hsJ.1) x
  exact ⟨v, p, ⟨⟨fun x t ht => by simpa using (hon t ht).eqn x, fun x t ht => (hon t ht).div_free x, fun x => hV0 _ x,
    fun z hz => (hon z.2 hz.2).vel z.1, fun z hz => (hon z.2 hz.2).pre z.1⟩, fun t ht => (hon t ht).per_v,
    fun t ht => (hon t ht).per_p⟩⟩

/-- **Global regularity for height-independent (2.5D) smooth periodic 3D flows (`ν ≥ 0`).**
Every smooth, divergence-free, 1-periodic 3D initial velocity `u₀` that does not depend on the height
coordinate `x 2` evolves into a global smooth periodic solution `(v, p)` on `[0, ∞)` with zero forcing,
for every viscosity `nu ≥ 0` (covering both 3D Navier–Stokes `nu > 0` and 3D Euler `nu = 0`). -/
theorem ns3d_height_independent_global {nu : ℝ} (hnu : 0 ≤ nu)
    {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) (hhi : IsHeightIndep u₀) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p :=
  global_of_every_time3 hnu fun _ hT => every_time_heightIndep hnu hT hu₀ hhi

end LeanBoard.HeightIndep
