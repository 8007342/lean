import LeanBoard.Euler2D.Plane
import LeanBoard.Euler2D.Apriori

/-!
# Smooth periodic flows without friction in the plane exist for all times

The end proof of `plan/euler-2d.md`. `E8` bounds the size of every solution on `[0, T]` by one number, and
`E4` gives a local solution that lasts for a time that depends only on that number. So every restart gains the same
time, and finitely many restarts reach `T`. Known mathematics (Wolibner 1933). It says nothing about space.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.Euler2D

/-! ### The end proof -/

/-- One restart: a solution on `[0, S]` and a local solution from a time `t₀ < S` that lasts longer. -/
theorem extend {S τ t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 S) (hS : S < t₀ + τ) {v w : Space 2 → ℝ → Space 2} {p q : Space 2 → ℝ → ℝ}
    (hv : NSOn 0 (Icc 0 S) v p) (hw : NSOn 0 (Icc 0 τ) w q) (h0 : ∀ x, w x 0 = v x t₀) :
    ∃ v' p', NSOn 0 (Icc 0 (t₀ + τ)) v' p' ∧ ∀ x, v' x 0 = v x 0 := by
  have hS0 : 0 < S := ht₀.1.trans_lt ht₀.2
  have hw' : NSOn 0 (Icc t₀ (t₀ + τ)) (fun x t => w x (-t₀ + t)) fun x t => q x (-t₀ + t) :=
    hw.shift (uniqueDiffOn_Icc (ht₀.2.trans hS)) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : ∀ t ∈ Ico t₀ S, ∀ x, v x t = w x (-t₀ + t) := fun t ht x => by
    have hb : 0 < S - t₀ := by linarith [ht₀.2]
    have h1 : NSOn 0 (Icc 0 (S - t₀)) (fun x s => v x (t₀ + s)) fun x s => p x (t₀ + s) :=
      hv.shift (uniqueDiffOn_Icc hb) fun s hs => ⟨by linarith [hs.1, ht₀.1], by linarith [hs.2]⟩
    have h2 := hw.mono (uniqueDiffOn_Icc hb) (Icc_subset_Icc_right (by linarith : S - t₀ ≤ τ))
    have h3 := h1.unique le_rfl hb h2 (fun y => by simp [h0]) (-t₀ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x
    simpa using h3
  obtain ⟨v', p', h1, h2⟩ := (hv.mono (uniqueDiffOn_Ico 0 S) Ico_subset_Icc_self).glue ht₀.1 ht₀.2 hS hw' he
  exact ⟨v', p', h1, fun x => h2 x 0 ⟨le_rfl, hS0⟩⟩

/-- A slice of a solution is an allowed start. -/
theorem slice {J : Set ℝ} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ} (hv : NSOn 0 J v p) {t : ℝ} (ht : t ∈ J) :
    InitialVelocityConditionPeriodic (v · t) :=
  ⟨⟨(hv t ht).div_free, contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ J)
    (g := fun z : Space 2 × ℝ => v z.1 z.2) (f := fun y : Space 2 => (y, t)) x ((hv t ht).vel x)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩⟩, (hv t ht).per_v⟩

/-- A solution on every `[0, T]`. -/
theorem every_time {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) {T : ℝ} (hT : 0 < T) :
    ∃ v p, NSOn 0 (Icc 0 T) v p ∧ ∀ x, v x 0 = u₀ x := by
  obtain ⟨B, hB0, hB⟩ := euler2_apriori hu₀ T
  obtain ⟨τ, hτ, hloc⟩ := euler2_local B
  have key : ∀ n : ℕ, ∃ S, 0 < S ∧ S ≤ T ∧ min T ((n + 1) * (τ / 2)) ≤ S ∧
      ∃ v p, NSOn 0 (Icc 0 S) v p ∧ ∀ x, v x 0 = u₀ x := by
    intro n
    induction n with
    | zero =>
      obtain ⟨v, p, h, h0⟩ := hloc u₀ hu₀ hB0
      have hm : 0 < min T (τ / 2) := lt_min hT (by linarith)
      exact ⟨min T (τ / 2), hm, min_le_left _ _, by simp, v, p, h.mono (uniqueDiffOn_Icc hm)
        (Icc_subset_Icc_right ((min_le_right _ _).trans (by linarith))), h0⟩
    | succ n ih =>
      obtain ⟨S, hS, hST, hle, v, p, h, h0⟩ := ih
      have ht₀ : max 0 (S - τ / 2) ∈ Ico 0 S := ⟨le_max_left _ _, max_lt hS (by linarith)⟩
      have hle2 : S + τ / 2 ≤ max 0 (S - τ / 2) + τ := by linarith [le_max_right 0 (S - τ / 2)]
      obtain ⟨w, q, hw, hw0⟩ := hloc _ (slice h (Ico_subset_Icc_self ht₀))
        (hB S hS hST v p (h.mono (uniqueDiffOn_Ico 0 S) Ico_subset_Icc_self) h0 _ ht₀)
      obtain ⟨v', p', h1, h2⟩ := extend ht₀ (by linarith) h hw hw0
      have hm : 0 < min T (S + τ / 2) := lt_min hT (by linarith)
      refine ⟨min T (S + τ / 2), hm, min_le_left _ _, le_min (min_le_left _ _) ?_, v', p',
        h1.mono (uniqueDiffOn_Icc hm) (Icc_subset_Icc_right ((min_le_right _ _).trans hle2)),
        fun x => (h2 x).trans (h0 x)⟩
      push_cast
      rcases min_le_iff.1 hle with h3 | h3
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (T / (τ / 2))
  obtain ⟨S, hS, hST, hle, v, p, h, h0⟩ := key n
  have h1 : T ≤ (n + 1) * (τ / 2) := by
    rw [div_le_iff₀ (by linarith)] at hn
    linarith
  rw [min_eq_left h1] at hle
  exact ⟨v, p, le_antisymm hST hle ▸ h, h0⟩

/-- Solutions on every `[0, T]` are pieces of one solution for all times. -/
theorem global_of_every_time2 {u₀ : Space 2 → Space 2}
    (h : ∀ T : ℝ, 0 < T → ∃ v p, NSOn 0 (Icc 0 T) v p ∧ ∀ x, v x 0 = u₀ x) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p := by
  choose V P hns hV0 using fun n : ℕ => h ((n : ℝ) + 1) (by positivity)
  have hsub : ∀ m n : ℕ, m ≤ n → NSOn 0 (Icc 0 ((m : ℝ) + 1)) (V n) (P n) := fun m n hmn =>
    (hns n).mono (uniqueDiffOn_Icc (by positivity)) (Icc_subset_Icc_right (by exact_mod_cast Nat.succ_le_succ hmn))
  have hv : ∀ m n : ℕ, m ≤ n → ∀ s ∈ Icc (0 : ℝ) (m + 1), ∀ x, V m x s = V n x s := fun m n hmn =>
    (hns m).unique le_rfl (by positivity) (hsub m n hmn) fun x => (hV0 m x).trans (hV0 n x).symm
  let v : Space 2 → ℝ → Space 2 := fun x t => V ⌊t⌋₊ x t
  let p : Space 2 → ℝ → ℝ := fun x t => P ⌊t⌋₊ x t - P ⌊t⌋₊ 0 t
  have hon : NSOn 0 (Ici 0) v p := fun t ht => by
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

/-- **The plane without friction.** Every smooth flow in the plane without divergence that repeats with period 1 in both
directions is the start of a solution of Euler's equations, without friction and without outside force, for all times
`t ≥ 0`: a velocity and a pressure, both smooth and periodic. -/
theorem plane_euler_global {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p := by
  exact global_of_every_time2 fun _ hT => every_time hu₀ hT

end LeanBoard.Euler2D
