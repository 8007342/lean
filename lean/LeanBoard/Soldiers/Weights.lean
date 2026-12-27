import LeanBoard.Defs.Soldiers

/-!
# Conway's soldiers: row 5 is out of reach

Choose a target square on row 5. Give every square a weight: a power of `g = 0.618…`, which is 1 divided by the golden
ratio. The exponent is the number of steps from the square to the target. So the target weighs 1, its neighbours weigh
`g`, and so on. The number `g` has the property `g + g² = 1`.

* `jump_weight`: no move makes an army heavier. A jump straight towards the target keeps the weight: two pegs with the
  weights `g^(d+2)` and `g^(d+1)` become one with the weight `g^d`. All other jumps lose weight.
* `half_plane_weighs_one`: all squares on row 0 and below, infinitely many, together weigh exactly 1.
* `army_lt_one`: so a finite army there weighs less than 1. A peg on the target would weigh 1 alone.
* `not_reach`: so no finite army reaches row 5, or a higher one.
-/

open Soldiers

namespace LeanBoard.Soldiers

/-- `g = 0.618…`, 1 divided by the golden ratio. -/
noncomputable def g : ℝ := Real.goldenRatio⁻¹

lemma g_pos : 0 < g := inv_pos.2 Real.goldenRatio_pos

lemma g_lt_one : g < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

lemma g_sq : g + g ^ 2 = 1 := by
  have h := Real.goldenRatio_sq
  have h0 := Real.goldenRatio_ne_zero
  unfold g
  generalize Real.goldenRatio = f at h h0 ⊢
  field_simp
  linarith

/-- The number of steps from the square `p` to the target `t`, right, left, up or down. -/
def steps (t p : ℤ × ℤ) : ℕ := (p.1 - t.1).natAbs + (p.2 - t.2).natAbs

/-- The weight of a square. -/
noncomputable def weight (t p : ℤ × ℤ) : ℝ := g ^ steps t p

lemma weight_pos (t p : ℤ × ℤ) : 0 < weight t p := pow_pos g_pos _

lemma weight_self (t : ℤ × ℤ) : weight t t = 1 := by simp [weight, steps]

/-- Three squares in a line, seen from the target: the third weighs at most as much as the other two. -/
lemma three_in_line (d e : ℤ) (he : e = 1 ∨ e = -1) :
    g ^ (d + 2 * e).natAbs ≤ g ^ d.natAbs + g ^ (d + e).natAbs := by
  have h1 := pow_pos g_pos d.natAbs
  have h2 := pow_pos g_pos (d + e).natAbs
  by_cases h : d.natAbs = (d + 2 * e).natAbs + 2 ∧ (d + e).natAbs = (d + 2 * e).natAbs + 1
  · rw [h.1, h.2]
    refine le_of_eq ?_
    calc g ^ (d + 2 * e).natAbs = g ^ (d + 2 * e).natAbs * (g + g ^ 2) := by rw [g_sq, mul_one]
      _ = _ := by ring
  · have h3 : g ^ (d + 2 * e).natAbs ≤ g ^ d.natAbs :=
      pow_le_pow_of_le_one g_pos.le g_lt_one.le (by rcases he with rfl | rfl <;> omega)
    linarith

/-- **No move makes an army heavier.** -/
lemma jump_weight (t : ℤ × ℤ) {A B : Finset (ℤ × ℤ)} (h : Jump A B) : ∑ p ∈ B, weight t p ≤ ∑ p ∈ A, weight t p := by
  obtain ⟨x, y, dx, dy, hd, hp, hq, hz, rfl⟩ := h
  have hne : (x + dx, y + dy) ≠ (x, y) := fun h => by
    simp only [Prod.mk.injEq] at h hd
    omega
  have key : weight t (x + 2 * dx, y + 2 * dy) ≤ weight t (x, y) + weight t (x + dx, y + dy) := by
    simp only [weight, steps, pow_add]
    simp only [Prod.mk.injEq] at hd
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := mul_le_mul_of_nonneg_right (three_in_line (x - t.1) 1 (Or.inl rfl)) (pow_pos g_pos (y - t.2).natAbs).le
      rw [add_mul] at h
      convert h using 4 <;> ring_nf
    · have h := mul_le_mul_of_nonneg_right (three_in_line (x - t.1) (-1) (Or.inr rfl))
        (pow_pos g_pos (y - t.2).natAbs).le
      rw [add_mul] at h
      convert h using 4 <;> ring_nf
    · have h := mul_le_mul_of_nonneg_left (three_in_line (y - t.2) 1 (Or.inl rfl)) (pow_pos g_pos (x - t.1).natAbs).le
      rw [mul_add] at h
      convert h using 4 <;> ring_nf
    · have h := mul_le_mul_of_nonneg_left (three_in_line (y - t.2) (-1) (Or.inr rfl))
        (pow_pos g_pos (x - t.1).natAbs).le
      rw [mul_add] at h
      convert h using 4 <;> ring_nf
  rw [Finset.sum_insert fun h => hz (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)),
    ← Finset.add_sum_erase A _ hp, ← Finset.add_sum_erase (A.erase (x, y)) _ (Finset.mem_erase.2 ⟨hne, hq⟩)]
  linarith

lemma reach_weight (t : ℤ × ℤ) {A B : Finset (ℤ × ℤ)} (h : Relation.ReflTransGen Jump A B) :
    ∑ p ∈ B, weight t p ≤ ∑ p ∈ A, weight t p := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact (jump_weight t h).trans ih

/-- One row, seen from its square `a`: `… + g² + g + 1 + g + g² + …`. -/
lemma row_sum (a : ℤ) : HasSum (fun x : ℤ => g ^ (x - a).natAbs) ((1 - g)⁻¹ + g * (1 - g)⁻¹) := by
  have h := hasSum_geometric_of_lt_one g_pos.le g_lt_one
  have h0 : HasSum (fun x : ℤ => g ^ x.natAbs) ((1 - g)⁻¹ + g * (1 - g)⁻¹) := by
    refine HasSum.of_nat_of_neg_add_one (by simpa using h) ?_
    convert h.mul_left g using 2 with n
    rw [← pow_succ']
    congr 1
  exact (Equiv.subRight a).hasSum_iff.2 h0

/-- **The whole half plane weighs exactly 1**: all squares on row 0 and below, seen from a square on row 5. -/
theorem half_plane_weighs_one (a : ℤ) : HasSum (fun p : {p : ℤ × ℤ // p.2 ≤ 0} => weight (a, 5) p) 1 := by
  have h := hasSum_geometric_of_lt_one g_pos.le g_lt_one
  have hr := row_sum a
  have hc := h.mul_left (g ^ 5)
  have n1 : (0 : ℤ → ℝ) ≤ fun x => g ^ (x - a).natAbs := fun x => (pow_pos g_pos _).le
  have n2 : (0 : ℕ → ℝ) ≤ fun y => g ^ 5 * g ^ y := fun y => (mul_pos (pow_pos g_pos _) (pow_pos g_pos _)).le
  have hs := hr.summable.mul_of_nonneg hc.summable n1 n2
  have h1 := hr.mul hc hs
  have e : ((1 - g)⁻¹ + g * (1 - g)⁻¹) * (g ^ 5 * (1 - g)⁻¹) = 1 := by
    have h2 : 1 - g = g ^ 2 := by linarith [g_sq]
    have h3 := g_pos.ne'
    rw [h2]
    field_simp
    linarith [g_sq]
  rw [e] at h1
  let E : {p : ℤ × ℤ // p.2 ≤ 0} ≃ ℤ × ℕ :=
    { toFun := fun p => (p.1.1, (-p.1.2).toNat)
      invFun := fun q => ⟨(q.1, -(q.2 : ℤ)), by simp⟩
      left_inv := fun p => by
        obtain ⟨⟨x, y⟩, hy⟩ := p
        simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]
        simp only at hy
        omega
      right_inv := fun q => by simp }
  refine (E.hasSum_iff.2 h1).congr_fun ?_
  rintro ⟨⟨x, y⟩, hy⟩
  simp only at hy
  simp only [Function.comp_apply, weight, steps, E, Equiv.coe_fn_mk]
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- **A finite army on row 0 and below weighs less than 1**, seen from a square on row 5. -/
theorem army_lt_one (a : ℤ) {A : Finset (ℤ × ℤ)} (hA : ∀ p ∈ A, p.2 ≤ 0) : ∑ p ∈ A, weight (a, 5) p < 1 := by
  classical
  -- one more square `q` in the half plane
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((0 : ℤ), -(n : ℤ)) ∉ A := by
    by_contra! h
    exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((0 : ℤ), -(n : ℤ)))
      (fun m n h => by simpa using h) h A.finite_toSet
  have hB : ∀ p ∈ insert ((0 : ℤ), -(n : ℤ)) A, p.2 ≤ 0 := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · simp
    · exact hA p hp
  have h1 := sum_le_hasSum ((insert ((0 : ℤ), -(n : ℤ)) A).subtype fun p => p.2 ≤ 0) (fun p _ => (weight_pos _ _).le)
    (half_plane_weighs_one a)
  rw [Finset.sum_subtype_of_mem (fun p => weight (a, 5) p) hB, Finset.sum_insert hn] at h1
  linarith [weight_pos (a, 5) ((0 : ℤ), -(n : ℤ))]

/-- **No finite army reaches row 5 or a higher one.** -/
theorem not_reach (m : ℕ) {n : ℤ} (hn : 5 ≤ n) : ¬ CanReach m n := by
  rintro ⟨A, B, -, hA, hAB, ⟨a, y⟩, hp, rfl⟩
  have h1 : (1 : ℝ) ≤ ∑ p ∈ B, weight (a, y) p := by
    rw [← weight_self (a, y)]
    exact Finset.single_le_sum (f := weight (a, y)) (fun p _ => (weight_pos _ _).le) hp
  -- seen from a higher row, the army is even lighter
  have h2 : ∑ p ∈ A, weight (a, y) p ≤ ∑ p ∈ A, weight (a, 5) p := by
    refine Finset.sum_le_sum fun p hp => pow_le_pow_of_le_one g_pos.le g_lt_one.le ?_
    have := hA p hp
    simp only [steps]
    simp only at hn
    omega
  exact absurd (h1.trans ((reach_weight (a, y) hAB).trans h2)) (not_le.2 (army_lt_one a hA))

end LeanBoard.Soldiers
