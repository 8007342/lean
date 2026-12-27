import LeanBoard.Defs.Vorticity
import LeanBoard.NS3D.TimeSet

/-!
# DRAFT: smooth periodic flows without friction in the plane exist for all times

**Status: DRAFT, not trusted.** The proposed statement is `plane_euler_global`. The milestones `E1` to `E8` have `sorry`
here; the end proof from them has none. `E1` to `E3` are proved in `LeanBoard/Euler2D/Local.lean`.
Plan: `plan/euler-2d.md`. Known mathematics (Wolibner 1933). It says nothing about space.

Clay's definition is used with `nu = 0`. It asks `nu` for nothing: `0 • Δ v` is 0, and what is left is Euler's equation
`∂v/∂t + (v · ∇)v = -∇p`. Clay's problem itself is only about `nu > 0`; this is a use of the same definition.

Route: a local solution whose time depends only on the `H³` size of the start (`E1` to `E4`), and a bound for
that size on every `[0, T]` (`E5` to `E8`). The bound uses maxima only, so the cut-off waves never have to keep the
maximum of the vorticity.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.Euler2D

/-! ### Words -/

/-- The partial derivative of a function on the plane in the direction `j`. -/
noncomputable def pd (j : Fin 2) (f : Space 2 → ℝ) (x : Space 2) : ℝ := fderiv ℝ f x (EuclideanSpace.single j 1)

/-- `∂₀∂₀f + ∂₁∂₁f`. -/
noncomputable def lap (f : Space 2 → ℝ) (x : Space 2) : ℝ := pd 0 (pd 0 f) x + pd 1 (pd 1 f) x

/-- The size that decides how long a local solution lasts: energy, and the maximum of `∇Δu`. -/
def SizeLE (B : ℝ) (u : Space 2 → Space 2) : Prop :=
  (∫ x in box 2, ‖u x‖ ^ 2) ≤ B ∧ ∀ i j x, |pd j (lap fun y => u y i) x| ≤ B

/-! ### `E1` to `E4`: a local solution, in space, then in the plane -/

/-- **E1.** In `H^m`, `m ≥ 3`, the nonlinear term costs no derivative: its product with the flow is at most the `H³`
norm times the square of the `H^m` norm. This is the replacement for friction. -/
theorem galerkin3_nonlin_Hm (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (u : Mode3), SupportedIn3 N u →
    IsRealMode3 u → IsDivFreeMode3 u →
    |(∑ k ∈ freqBox3 N, (sobolevWeight3 k : ℂ) ^ m * vecInner3 (advectMode3 u u k) (u k)).re| ≤
      C * √(sobolevNormSq3 3 u) * sobolevNormSq3 m u := by
  sorry

/-- **E2.** One time and one bound in every `H^m` for all cut-offs. The time depends only on the `H³` norm of the
start. -/
theorem galerkin3_Hm_local (R : ℝ) : ∃ T : ℝ, 0 < T ∧ ∀ u₀ : Mode3, RapidDecay3 u₀ → sobolevNormSq3 3 u₀ ≤ R →
    ∀ m : ℕ, ∃ M : ℝ, ∀ (nu : ℝ) (N : ℕ) (u : ℝ → Mode3), 0 ≤ nu → IsGalerkinSol3 N nu u₀ u →
      ∀ t ∈ Icc 0 T, sobolevNormSq3 m (u t) ≤ M := by
  sorry

/-- **E3.** Smooth periodic flows without friction in space, for a time that depends only on the `H³` norm. -/
theorem euler3_local (R : ℝ) : ∃ T : ℝ, 0 < T ∧ ∀ (u₀ : Space 3 → Space 3) (m₀ : Mode3), RapidDecay3 m₀ →
    IsRealMode3 m₀ → IsDivFreeMode3 m₀ → (∀ x, evalMode3 m₀ x = u₀ x) → sobolevNormSq3 3 m₀ ≤ R →
    ∃ v p, LocalNavierStokesPeriodic 0 T u₀ v p := by
  sorry

/-- **E4.** The same in the plane: a flow in space that starts without the third direction stays without it. -/
theorem euler2_local (B : ℝ) : ∃ τ : ℝ, 0 < τ ∧ ∀ u₀ : Space 2 → Space 2, InitialVelocityConditionPeriodic u₀ →
    SizeLE B u₀ → ∃ v p, NSOn 0 (Icc 0 τ) v p ∧ ∀ x, v x 0 = u₀ x := by
  sorry

/-! ### `E5` to `E8`: the bound on every `[0, T]` -/

/-- **E5.** A barrier for a quantity that is carried by a flow `U`. If at every place where it is largest and equal to
`b` it grows along the flow more slowly than `b`, it never reaches `b`. -/
theorem carried_lt_barrier {T : ℝ} {g : Space 2 → ℝ → ℝ} {U : Space 2 → ℝ → Space 2} {b b' : ℝ → ℝ}
    (hg : ContinuousOn (fun z : Space 2 × ℝ => g z.1 z.2) (univ ×ˢ Ico 0 T))
    (hper : ∀ t ∈ Ico 0 T, IsOnePeriodic (g · t))
    (hb : ContinuousOn b (Ico 0 T)) (hb' : ∀ t ∈ Ioo 0 T, HasDerivAt b (b' t) t) (h0 : ∀ x, g x 0 < b 0)
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, g y t ≤ b t) → g x t = b t →
      ∃ A : Space 2 × ℝ →L[ℝ] ℝ, HasFDerivAt (fun z : Space 2 × ℝ => g z.1 z.2) A (x, t) ∧ A (U x t, 1) < b' t) :
    ∀ t ∈ Ico 0 T, ∀ x, g x t < b t := by
  sorry

/-- **E6.** The logarithmic estimate, for maxima only. If `Δψ = ∂ₗw`, then the first derivatives of `ψ` are bounded by
the maximum of `w` times a logarithm, plus a small multiple of the maximum of `∇w`. -/
theorem gradient_log_bound : ∃ C : ℝ, 0 < C ∧ ∀ (ψ w : Space 2 → ℝ) (l : Fin 2), ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ w →
    IsOnePeriodic ψ → (∀ x, lap ψ x = pd l w x) → ∀ W G δ : ℝ, 0 < δ → δ ≤ 1 → (∀ x, |w x| ≤ W) →
    (∀ j x, |pd j w x| ≤ G) → ∀ j x, |pd j ψ x| ≤ C * (δ * G + W * (1 + Real.log δ⁻¹)) := by
  sorry

/-- **E7.** What the flow carries: the vorticity itself, and its derivatives up to products with derivatives of `v`.
Here `mat f` is the change of `f` along the flow. -/
theorem vorticity_carried {T : ℝ} {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ} (hv : NSOn 0 (Ico 0 T) v p) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (x : Space 2) :
    let om : Space 2 → ℝ → ℝ := fun y s => vorticity (v · s) y
    let mat : (Space 2 → ℝ → ℝ) → ℝ := fun f => fderiv ℝ (fun z : Space 2 × ℝ => f z.1 z.2) (x, t) (v x t, 1)
    mat om = 0 ∧
    (∀ i, mat (fun y s => pd i (om · s) y) = -∑ j, pd i (fun y => v y t j) x * pd j (om · t) x) ∧
    ∀ i l, mat (fun y s => pd i (pd l (om · s)) y) =
      -∑ j, (pd i (pd l fun y => v y t j) x * pd j (om · t) x + pd l (fun y => v y t j) x * pd i (pd j (om · t)) x +
        pd i (fun y => v y t j) x * pd l (pd j (om · t)) x) := by
  sorry

/-- **E8.** On every `[0, T]` the size is bounded by a number that depends only on `T` and the start. -/
theorem euler2_apriori {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) (T : ℝ) :
    ∃ B : ℝ, SizeLE B u₀ ∧ ∀ S : ℝ, 0 < S → S ≤ T → ∀ v p, NSOn 0 (Ico 0 S) v p → (∀ x, v x 0 = u₀ x) →
      ∀ t ∈ Ico 0 S, SizeLE B (v · t) := by
  sorry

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
