import LeanBoard.Proofs.ZeroFreeRegion.DerivBound
import LeanBoard.Proofs.ZeroFreeRegion.LowerBound

namespace ZeroFreeRegion

/-- There is `c > 0` such that the Riemann zeta function has no zero `s` with `|Im s| ≥ 3` and
`Re s ≥ 1 - c / (log |Im s|) ^ 9`. -/
theorem zero_free_region : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 3 ≤ |s.im| → 1 - c / Real.log |s.im| ^ 9 ≤ s.re →
    riemannZeta s ≠ 0 := by
  obtain ⟨B, hB, hder⟩ := norm_deriv_zeta_le_log_sq
  obtain ⟨b, hb, hlow⟩ := lower_bound
  obtain ⟨a, ha⟩ : ∃ a, a = min 1 (b / (32 * B ^ 4)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := ha ▸ min_le_left _ _
  have hab : a * (32 * B ^ 4) ≤ b := (le_div_iff₀ (by positivity)).1 (ha ▸ min_le_right _ _)
  refine ⟨a / 16, by positivity, fun s ht hβ hz => ?_⟩
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  have hL := one_lt_log ht
  set L := Real.log |s.im| with hLdef
  have hL0 : 0 < L := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / L := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hL0]; exact hL.le
  have huL : u * L = 1 := by rw [hu]; field_simp
  have e9 : a / 16 / L ^ 9 = a * u ^ 9 / 16 := by rw [hu]; field_simp
  have e16 : 1 / (16 * L) = u / 16 := by rw [hu]; field_simp
  have h9 : u ^ 9 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
  have h90 : 0 < u ^ 9 := by positivity
  have hau : a * u ^ 9 ≤ u := by nlinarith
  rw [e9] at hβ
  let w : ℂ := ⟨1 + a * u ^ 9, s.im⟩
  let S : Set ℂ := Set.Icc s.re (1 + a * u ^ 9) ×ℂ {s.im}
  have hS : Convex ℝ S :=
    ((convex_Icc _ _).linear_preimage Complex.reLm).inter ((convex_singleton _).linear_preimage Complex.imLm)
  have hau0 : 0 < a * u ^ 9 := by positivity
  have hmem : ∀ z ∈ S, s.re ≤ z.re ∧ z.re ≤ 1 + a * u ^ 9 ∧ z.im = s.im := fun z hz =>
    ⟨hz.1.1, hz.1.2, hz.2⟩
  have hmv := hS.norm_image_sub_le_of_norm_deriv_le (f := riemannZeta) (C := B * L ^ 2) (x := s) (y := w)
    (fun z hz => by
      refine differentiableAt_riemannZeta ?_
      rintro rfl
      have := (hmem 1 hz).2.2
      rw [← this] at ht
      norm_num at ht)
    (fun z hz => by
      obtain ⟨h2, h3, h4⟩ := hmem z hz
      have := hder z
      rw [h4, ← hLdef, e16] at this
      exact this ht (by linarith) (by linarith))
    ⟨⟨le_rfl, by linarith⟩, rfl⟩ ⟨⟨by simp only [w]; linarith, le_rfl⟩, rfl⟩
  have hws : ‖w - s‖ ≤ 2 * a * u ^ 9 := by
    have : w - s = ((1 + a * u ^ 9 - s.re : ℝ) : ℂ) :=
      Complex.ext (by rw [Complex.ofReal_re]; simp [w]) (by rw [Complex.ofReal_im]; simp [w])
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  rw [hz, sub_zero] at hmv
  have hw : ‖riemannZeta w‖ ≤ 2 * a * B * u ^ 7 := by
    calc ‖riemannZeta w‖ ≤ B * L ^ 2 * (2 * a * u ^ 9) := hmv.trans (by gcongr)
      _ = 2 * a * B * u ^ 7 * (u * L) ^ 2 := by ring
      _ = _ := by rw [huL]; ring
  have hl := hlow w (by simp only [w]; linarith) (by simp only [w]; linarith) (by simp only [w]; linarith)
  have hl2 : b * (a * u ^ 9) ^ 3 ≤ (2 * a * B * u ^ 7) ^ 4 * L := by
    calc b * (a * u ^ 9) ^ 3 = b * (w.re - 1) ^ 3 := by simp [w]
      _ ≤ ‖riemannZeta w‖ ^ 4 * L := hl
      _ ≤ _ := by gcongr
  have e1 : (2 * a * B * u ^ 7) ^ 4 * L = 16 * a * B ^ 4 * (a ^ 3 * u ^ 27) * (u * L) := by ring
  have e2 : b * (a * u ^ 9) ^ 3 = b * (a ^ 3 * u ^ 27) := by ring
  rw [e1, e2, huL, mul_one] at hl2
  have := le_of_mul_le_mul_right hl2 (by positivity)
  nlinarith

end ZeroFreeRegion
