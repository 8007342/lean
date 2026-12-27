import LeanBoard.Proofs.ClassicalZeroFree
import LeanBoard.Proofs.Erdos1084EasyUpperD2
import LeanBoard.Proofs.Erdos269Infinite
import LeanBoard.Proofs.Erdos835Known
import LeanBoard.Proofs.Erdos889V0Gt1
import LeanBoard.Proofs.FermatRightTriangle
import LeanBoard.Proofs.MertensThird
import LeanBoard.Proofs.PolyaVinogradov
import LeanBoard.Proofs.SchurFermat
import LeanBoard.Proofs.ZeroFreeRegion

/-!
# The conditions of the statements on numbers can be met

One small example for each statement with conditions. Where it is possible the theorem itself is applied to the example,
so Lean checks that the example meets every condition as the statement words it. The table is in
`research/lean/vacuity.md`.
-/

namespace LeanBoard.Vacuity

/-! ### The two zero-free regions -/

/-- Whatever `c` is, the region has points with `1/2 ≤ Re s < 1`, where the theorem says more than the classical fact
that there are no zeros with `Re s ≥ 1`. -/
theorem region_reaches_strip {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    ∃ s : ℂ, s.im = 3 ∧ 1 - c / L ≤ s.re ∧ 1 / 2 ≤ s.re ∧ s.re < 1 := by
  refine ⟨⟨1 - min (c / L) (1 / 2), 3⟩, rfl, ?_, ?_, ?_⟩
  · linarith [min_le_left (c / L) (1 / 2)]
  · linarith [min_le_right (c / L) (1 / 2)]
  · have : 0 < min (c / L) (1 / 2) := lt_min (by positivity) (by norm_num)
    change 1 - min (c / L) (1 / 2) < 1
    linarith

theorem log_three_pos : 0 < Real.log |(3 : ℝ)| := by rw [abs_of_pos (by norm_num)]; exact Real.log_pos (by norm_num)

example : ∃ s : ℂ, 1 / 2 ≤ s.re ∧ s.re < 1 ∧ riemannZeta s ≠ 0 := by
  obtain ⟨c, hc, h⟩ := ClassicalZeroFree.classical_zero_free_region
  obtain ⟨s, h1, h2, h3, h4⟩ := region_reaches_strip hc log_three_pos
  exact ⟨s, h3, h4, h s (by rw [h1]; norm_num) (by rw [h1]; exact h2)⟩

example : ∃ s : ℂ, 1 / 2 ≤ s.re ∧ s.re < 1 ∧ riemannZeta s ≠ 0 := by
  obtain ⟨c, hc, h⟩ := ZeroFreeRegion.zero_free_region
  obtain ⟨s, h1, h2, h3, h4⟩ := region_reaches_strip hc (pow_pos log_three_pos 9)
  exact ⟨s, h3, h4, h s (by rw [h1]; norm_num) (by rw [h1]; exact h2)⟩

/-! ### Erdős 1084

`f 2 n` is a supremum of natural numbers. Lean gives such a supremum the value 0 when there is no bound, and then
`f 2 n < 3 n` would say nothing. There is a bound, and `f 2 2` is not 0. -/

theorem unitDistNum_le {d n : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d))) (hs : s.card = n) :
    unitDistNum s ≤ (n + 1).choose 2 := by
  unfold unitDistNum
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_sym2, hs])

theorem le_f {d n : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d))) (hs : s.card = n)
    (h1 : Metric.IsSeparated' 1 (s : Set (EuclideanSpace ℝ (Fin d)))) : unitDistNum s ≤ Erdos1084.f d n := by
  have inner : ∀ t : Finset (EuclideanSpace ℝ (Fin d)),
      (⨆ (_ : t.card = n) (_ : Metric.IsSeparated' 1 (t : Set (EuclideanSpace ℝ (Fin d)))), unitDistNum t) ≤
        (n + 1).choose 2 := fun t => ciSup_le' fun ht => ciSup_le' fun _ => unitDistNum_le t ht
  have h : BddAbove (Set.range fun t : Finset (EuclideanSpace ℝ (Fin d)) =>
      ⨆ (_ : t.card = n) (_ : Metric.IsSeparated' 1 (t : Set (EuclideanSpace ℝ (Fin d)))), unitDistNum t) :=
    ⟨(n + 1).choose 2, by rintro _ ⟨t, rfl⟩; exact inner t⟩
  unfold Erdos1084.f
  refine le_trans ?_ (le_ciSup h s)
  simp [hs, h1]

/-- Two points at distance 1. -/
theorem one_le_f_two : 1 ≤ Erdos1084.f 2 2 := by
  classical
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hd : dist (0 : EuclideanSpace ℝ (Fin 2)) e = 1 := by simp [e]
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e := by rw [← dist_pos, hd]; norm_num
  refine le_trans ?_ (le_f {0, e} (Finset.card_pair hne) ?_)
  · unfold unitDistNum
    refine Finset.card_pos.2 ⟨s(0, e), Finset.mem_filter.2 ⟨by simp, ?_⟩⟩
    have h : s((s(0, e) : Sym2 _).out.1, (s(0, e) : Sym2 _).out.2) = s(0, e) := Quot.out_eq _
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hd]
    · rw [h1, h2, dist_comm, hd]
  · intro x hx y hy hxy
    have key : dist x y = 1 := by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hd
      · rw [dist_comm, hd]
      · exact absurd rfl hxy
    change 1 ≤ edist x y
    rw [edist_dist, key, ENNReal.ofReal_one]

example : 1 ≤ Erdos1084.f 2 2 ∧ Erdos1084.f 2 2 < 3 * 2 :=
  ⟨one_le_f_two, Erdos1084.erdos_1084.variants.easy_upper_d2 two_ne_zero⟩

/-! ### Erdős 269: the primes that leave remainder 1 after division by 4, an infinite set that is not all primes -/

example : Irrational (Erdos269.series {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 4]}) :=
  Erdos269.erdos_269.variants.infinite _ (fun _ hp => hp.1) (Nat.infinite_setOfPred_prime_modEq_one (by norm_num))

/-- Lean's sum starts at `n = 0`, with the term `1 / 1`. So it is 1 more than the sum in words, which changes nothing
about being irrational. -/
example (P : Set ℕ) : Erdos269.partialLcm P 0 = 1 := by simp [Erdos269.partialLcm]

example : (3 : ℕ) ∉ {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 4]} := by
  rintro ⟨-, h⟩
  exact absurd h (by decide)

/-! ### Erdős 835: `k = 3`, and the number of colours is finite, so "more than 4" is not true by an infinite value -/

example : 4 < (SimpleGraph.johnson (2 * 3) 3).chromaticNumber ∧
    (SimpleGraph.johnson (2 * 3) 3).chromaticNumber ≠ ⊤ :=
  ⟨lt_of_eq_of_lt (by norm_num) (Erdos835.johnsonGraph_2k_k_chromaticNumber_known_cases 3 le_rfl (by norm_num)),
    SimpleGraph.chromaticNumber_ne_top_iff_exists.2 ⟨_, SimpleGraph.colorable_of_fintype _⟩⟩

/-! ### Erdős 889: 5 is not one of the exceptions -/

example : 1 < Erdos889.v₀ 5 := Erdos889.erdos_889.variants.v0_gt_1 5 (by decide)

/-! ### Fermat's right-triangle theorem: without the condition on `y`, or the one on `z`, it is false -/

example : (2 : ℤ) ^ 4 - 1 ^ 4 ≠ 3 ^ 2 :=
  FermatRightTriangle.not_fourth_sub_fourth_eq_sq (by norm_num) (by norm_num) (by norm_num)

example : (2 : ℤ) ^ 4 - 0 ^ 4 = 4 ^ 2 ∧ (1 : ℤ) ^ 4 - 1 ^ 4 = 0 ^ 2 := by norm_num

/-! ### Mertens: how Lean reads the sums. The minus signs stand outside of the sum. -/

example : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |(∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (Real.log p / p)) - Real.log x| ≤ C := Mertens.mertens_first

example : ∃ M C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (1 / (p : ℝ))) - Real.log (Real.log x) - M| ≤ C / Real.log x :=
  Mertens.mertens_second

/-! ### Pólya–Vinogradov: the quadratic character modulo 3 is primitive -/

noncomputable def chi3 : DirichletCharacter ℂ 3 := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

theorem chi3_ne_one : chi3 ≠ 1 := by
  intro h
  have h2 := congrArg (fun χ : DirichletCharacter ℂ 3 => χ 2) h
  have e : quadraticChar (ZMod 3) 2 = -1 := by decide
  have e1 : (1 : DirichletCharacter ℂ 3) 2 = 1 := MulChar.one_apply (by decide)
  simp only [chi3, MulChar.ringHomComp_apply, e, e1] at h2
  norm_num at h2

theorem chi3_primitive : chi3.IsPrimitive := by
  rcases (Nat.dvd_prime Nat.prime_three).1 (DirichletCharacter.conductor_dvd_level chi3) with h | h
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h) chi3_ne_one
  · exact h

example : ∃ C : ℝ, ∀ M N : ℕ, ‖∑ n ∈ Finset.Ico M N, chi3 (n : ZMod 3)‖ ≤ C * √(3 : ℕ) * Real.log (3 : ℕ) := by
  obtain ⟨C, h⟩ := PolyaVinogradov.polya_vinogradov
  exact ⟨C, h 3 chi3 (by norm_num) chi3_primitive⟩

/-! ### Schur: the bound `N` is needed. For squares it cannot be 0, because of the prime 3. -/

example : ¬ ∃ x y z : ZMod 3, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 2 + y ^ 2 = z ^ 2 := by decide

example : ∃ p : ℕ, p.Prime ∧ ∃ x y z : ZMod p, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 2 + y ^ 2 = z ^ 2 := by
  obtain ⟨N, h⟩ := SchurFermat.exists_nonzero_fermat_mod_prime 2 (by norm_num)
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (N + 1)
  exact ⟨p, hp', h p hp' hp⟩

end LeanBoard.Vacuity
