import Mathlib

/-!
Paper proof (Ramsey for triangles, many colours). `ramseyBound 0 = 2`,
`ramseyBound (k+1) = (k+1) (ramseyBound k - 1) + 2`. Let `V` have at least `ramseyBound (k+1)` points,
every pair `x < y` coloured `c x y` in `K`, `#K ≤ k+1`. Take the least point `x₀`; the other points are
at least `(k+1)(ramseyBound k - 1) + 1`, so by pigeonhole one colour `a ∈ K` joins `x₀` to a set `F` of at
least `ramseyBound k` of them. If two points `y < z` of `F` have `c y z = a`, then `x₀, y, z` is a
monochromatic triangle. Otherwise the pairs of `F` use only `K.erase a`, with `k` colours: induction.
Mathlib: `Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to`, `Finset.min'`, `Finset.one_lt_card`.

The definitions `TriangleRamsey` and `ramseyBound` follow those of mysticflounder/schur-538
(https://github.com/mysticflounder/schur-538, commit 14666b3), licensed CC BY 4.0. The proof here is our own.
-/

namespace SchurFermat

/-- Every colouring of the pairs of `N` points with at most `k` colours has a monochromatic triangle. -/
def TriangleRamsey (k N : ℕ) : Prop :=
  ∀ (V K : Finset ℕ) (c : ℕ → ℕ → ℕ), K.card ≤ k → N ≤ V.card →
    (∀ x ∈ V, ∀ y ∈ V, x < y → c x y ∈ K) →
    ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x < y ∧ y < z ∧ c x y = c y z ∧ c x y = c x z

/-- The pigeonhole bound. -/
def ramseyBound : ℕ → ℕ
  | 0 => 2
  | k + 1 => (k + 1) * (ramseyBound k - 1) + 2

theorem ramseyBound_ge_two : ∀ k, 2 ≤ ramseyBound k
  | 0 => le_refl _
  | k + 1 => by simp only [ramseyBound]; omega

theorem triangleRamsey_ramseyBound (k : ℕ) : TriangleRamsey k (ramseyBound k) := by
  induction k with
  | zero =>
    intro V K c hK hV hc
    have hK0 : K = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨x, hx, y, hy, hxy⟩ := (Finset.one_lt_card (s := V)).mp (by simp only [ramseyBound] at hV; omega)
    rcases lt_or_gt_of_ne hxy with h | h
    · have := hc x hx y hy h
      simp [hK0] at this
    · have := hc y hy x hx h
      simp [hK0] at this
  | succ k ih =>
    intro V K c hK hV hc
    have h2 := ramseyBound_ge_two k
    have hVne : V.Nonempty := Finset.card_pos.mp (by simp only [ramseyBound] at hV; omega)
    have hx₀ := V.min'_mem hVne
    have hW : (V.erase (V.min' hVne)).card = V.card - 1 := Finset.card_erase_of_mem hx₀
    have hmaps : ∀ y ∈ V.erase (V.min' hVne), c (V.min' hVne) y ∈ K := fun y hy =>
      hc _ hx₀ _ (Finset.mem_of_mem_erase hy) (V.min'_lt_of_mem_erase_min' hVne hy)
    have hlt : K.card * (ramseyBound k - 1) < (V.erase (V.min' hVne)).card := by
      rw [hW]
      simp only [ramseyBound] at hV
      calc K.card * (ramseyBound k - 1) ≤ (k + 1) * (ramseyBound k - 1) := Nat.mul_le_mul_right _ hK
        _ < _ := by omega
    obtain ⟨a, haK, ha⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
    by_cases hex : ∃ y ∈ (V.erase (V.min' hVne)).filter (fun y => c (V.min' hVne) y = a),
        ∃ z ∈ (V.erase (V.min' hVne)).filter (fun y => c (V.min' hVne) y = a), y < z ∧ c y z = a
    · obtain ⟨y, hy, z, hz, hyz, hc'⟩ := hex
      rw [Finset.mem_filter] at hy hz
      refine ⟨_, hx₀, y, Finset.mem_of_mem_erase hy.1, z, Finset.mem_of_mem_erase hz.1,
        V.min'_lt_of_mem_erase_min' hVne hy.1, hyz, ?_, ?_⟩
      · rw [hy.2, hc']
      · rw [hy.2, hz.2]
    · push_neg at hex
      have hFV : (V.erase (V.min' hVne)).filter (fun y => c (V.min' hVne) y = a) ⊆ V :=
        fun y hy => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hy)
      obtain ⟨x, hx, y, hy, z, hz, h3⟩ := ih _ (K.erase a) c
        (by rw [Finset.card_erase_of_mem haK]; omega) (by omega)
        (fun y hy z hz hyz => Finset.mem_erase.mpr ⟨hex y hy z hz hyz, hc y (hFV hy) z (hFV hz) hyz⟩)
      exact ⟨x, hFV hx, y, hFV hy, z, hFV hz, h3⟩

end SchurFermat
