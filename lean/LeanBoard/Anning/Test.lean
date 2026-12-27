import LeanBoard.Anning.Bound

/-!
# Tests for the theorem of Anning and Erdős

* `whole_line`: the points `(n, 0)` are infinitely many, with whole-number distances. So the conditions can be met.
* `triangle`: a triangle with the sides 3, 4, 5 has whole-number distances and is on no line. So "infinitely many" is
  needed.
* `rational_circle`: infinitely many points on a circle whose distances are all rational. They are on no line. So "whole
  number" cannot be replaced by "fraction".
* `as_many_as_you_like`: for every number `N` there are more than `N` points with whole-number distances that are on no
  line. So no single bound serves for all such sets: the bound in `card_le` must depend on the distances.
-/

open Finset

namespace LeanBoard.Anning.Test

/-- All points of `S` are on one line. The same words as in the theorem. -/
def OnALine (S : Set E) : Prop := ∃ a b : E, a ≠ b ∧ S ⊆ {x | ∃ t : ℝ, x = a + t • (b - a)}

lemma cross_eq_zero {S : Set E} (h : OnALine S) {A B C : E} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) :
    cross A B C = 0 := by
  obtain ⟨a, b, -, hS⟩ := h
  obtain ⟨r, hr⟩ := hS hA
  obtain ⟨s, hs⟩ := hS hB
  obtain ⟨t, ht⟩ := hS hC
  rw [hr, hs, ht]
  simp [cross]
  ring

lemma dist_eq_of_sq {P Q : E} {d : ℝ} (hd : 0 ≤ d) (h : (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 = d ^ 2) : dist P Q = d := by
  rw [← dist_sq] at h
  exact (pow_left_inj₀ dist_nonneg hd two_ne_zero).1 h

/-- **The conditions can be met**: the whole numbers on a line. -/
theorem whole_line : (Set.range fun n : ℤ => (!₂[(n : ℝ), 0] : E)).Infinite ∧
    ∀ p ∈ Set.range (fun n : ℤ => (!₂[(n : ℝ), 0] : E)), ∀ q ∈ Set.range (fun n : ℤ => (!₂[(n : ℝ), 0] : E)),
      ∃ n : ℤ, dist p q = n := by
  constructor
  · refine Set.infinite_range_of_injective fun m n h => ?_
    have h0 := congrArg (fun p : E => p 0) h
    simpa using h0
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨|m - n|, dist_eq_of_sq (by positivity) ?_⟩
    simp

/-- **"Infinitely many" is needed**: the triangle with the sides 3, 4, 5. -/
theorem triangle : (∀ p ∈ ({!₂[0, 0], !₂[3, 0], !₂[0, 4]} : Set E), ∀ q ∈ ({!₂[0, 0], !₂[3, 0], !₂[0, 4]} : Set E),
    ∃ n : ℤ, dist p q = n) ∧ ¬ OnALine ({!₂[0, 0], !₂[3, 0], !₂[0, 4]} : Set E) := by
  constructor
  · have h01 : dist (!₂[0, 0] : E) !₂[3, 0] = 3 := dist_eq_of_sq (by norm_num) (by norm_num)
    have h02 : dist (!₂[0, 0] : E) !₂[0, 4] = 4 := dist_eq_of_sq (by norm_num) (by norm_num)
    have h12 : dist (!₂[3, 0] : E) !₂[0, 4] = 5 := dist_eq_of_sq (by norm_num) (by norm_num)
    rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨3, by rw [h01]; norm_num⟩
    · exact ⟨4, by rw [h02]; norm_num⟩
    · exact ⟨3, by rw [dist_comm, h01]; norm_num⟩
    · exact ⟨0, by simp⟩
    · exact ⟨5, by rw [h12]; norm_num⟩
    · exact ⟨4, by rw [dist_comm, h02]; norm_num⟩
    · exact ⟨5, by rw [dist_comm, h12]; norm_num⟩
    · exact ⟨0, by simp⟩
  · intro h
    have := cross_eq_zero h (A := !₂[0, 0]) (B := !₂[3, 0]) (C := !₂[0, 4]) (by simp) (by simp) (by simp)
    simp [cross] at this

/-! ### Rational distances -/

/-- `m = n + 2` gives a right triangle with the sides `m² - 1`, `2m` and `m² + 1`. This is its cosine. -/
noncomputable def co (n : ℕ) : ℝ := (((n : ℝ) + 2) ^ 2 - 1) / (((n : ℝ) + 2) ^ 2 + 1)

/-- This is its sine. -/
noncomputable def si (n : ℕ) : ℝ := 2 * ((n : ℝ) + 2) / (((n : ℝ) + 2) ^ 2 + 1)

lemma co_sq_add_si_sq (n : ℕ) : co n ^ 2 + si n ^ 2 = 1 := by
  unfold co si
  field_simp
  ring

/-- The point of the unit circle at twice the angle. -/
noncomputable def pt (n : ℕ) : E := !₂[co n ^ 2 - si n ^ 2, 2 * co n * si n]

/-- The points are on the unit circle. -/
theorem pt_on_circle (n : ℕ) : dist (pt n) 0 = 1 := by
  refine dist_eq_of_sq zero_le_one ?_
  simp only [pt, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (co n ^ 2 + si n ^ 2 + 1) * co_sq_add_si_sq n

/-- The distance of two of these points is twice the sine of the difference of the half angles. -/
lemma dist_pt (i j : ℕ) : dist (pt i) (pt j) = 2 * |si i * co j - co i * si j| := by
  refine dist_eq_of_sq (by positivity) ?_
  rw [mul_pow, sq_abs]
  simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hi := co_sq_add_si_sq i
  have hj := co_sq_add_si_sq j
  linear_combination (co i ^ 2 + si i ^ 2 + 1 - 2 * (co j ^ 2 + si j ^ 2)) * hi + (co j ^ 2 + si j ^ 2 - 1) * hj

/-- The same as a fraction of whole numbers. -/
lemma dist_pt_eq (i j : ℕ) : dist (pt i) (pt j) =
    (|4 * ((i + 2) * ((j + 2) ^ 2 - 1) - ((i + 2) ^ 2 - 1) * (j + 2))| : ℤ) /
      ((((i + 2) ^ 2 + 1 : ℕ) : ℝ) * ((j + 2) ^ 2 + 1 : ℕ)) := by
  have h : si i * co j - co i * si j = ((2 * ((i + 2) * ((j + 2) ^ 2 - 1) - ((i + 2) ^ 2 - 1) * (j + 2)) : ℤ) : ℝ) /
      ((((i + 2) ^ 2 + 1 : ℕ) : ℝ) * ((j + 2) ^ 2 + 1 : ℕ)) := by
    unfold co si
    push_cast
    field_simp
  rw [dist_pt, h, abs_div, abs_of_pos (by positivity : 0 < (((i + 2) ^ 2 + 1 : ℕ) : ℝ) * ((j + 2) ^ 2 + 1 : ℕ)),
    ← mul_div_assoc]
  congr 1
  push_cast
  rw [← abs_two, ← abs_mul, abs_two]
  congr 1
  ring

lemma pt_injective : Function.Injective pt := by
  intro i j h
  have h0 := dist_pt_eq i j
  rw [h, dist_self, eq_comm, div_eq_zero_iff] at h0
  have h1 := h0.resolve_right (by positivity)
  have h2 : (4 : ℤ) * ((i + 2) * ((j + 2) ^ 2 - 1) - ((i + 2) ^ 2 - 1) * (j + 2)) = 0 :=
    abs_eq_zero.1 (Int.cast_eq_zero.1 h1)
  have h3 : 4 * (((j : ℤ) - i) * ((i + 2) * (j + 2) + 1)) = 0 := by linear_combination h2
  have h4 := (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by norm_num))).resolve_right (by positivity)
  omega

lemma first_three {S : Set E} {D : ℝ} (hD : D ≠ 0) (h : ∀ n < 3, D • pt n ∈ S) : ¬ OnALine S := by
  intro hl
  have := cross_eq_zero hl (h 0 (by norm_num)) (h 1 (by norm_num)) (h 2 (by norm_num))
  simp [cross, pt, co, si] at this
  norm_num at this
  rcases this with h | h
  · exact hD h
  · exact hD (by linarith)

/-- **Whole numbers cannot be replaced by fractions**: infinitely many points of the unit circle, all with rational
distances, on no line. -/
theorem rational_circle : (Set.range pt).Infinite ∧ (∀ p ∈ Set.range pt, dist p 0 = 1) ∧
    (∀ p ∈ Set.range pt, ∀ q ∈ Set.range pt, ∃ r : ℚ, dist p q = r) ∧ ¬ OnALine (Set.range pt) := by
  refine ⟨Set.infinite_range_of_injective pt_injective, ?_, ?_, first_three one_ne_zero fun n _ => ⟨n, by simp⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact pt_on_circle n
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨(|4 * ((i + 2) * ((j + 2) ^ 2 - 1) - ((i + 2) ^ 2 - 1) * (j + 2))| : ℤ) /
      ((((i + 2) ^ 2 + 1 : ℕ) : ℚ) * ((j + 2) ^ 2 + 1 : ℕ)), by rw [dist_pt_eq]; push_cast; rfl⟩

/-- **As many as you like, but not infinitely many**: for every `N` there are `N + 3` points with whole-number distances
that are on no line. Take points of the circle above and make it larger. -/
theorem as_many_as_you_like (N : ℕ) : ∃ S : Finset E, S.card = N + 3 ∧
    (∀ p ∈ S, ∀ q ∈ S, ∃ n : ℤ, dist p q = n) ∧ ¬ OnALine (S : Set E) := by
  classical
  set M : ℕ := ∏ n ∈ range (N + 3), ((n + 2) ^ 2 + 1) with hM
  have hM0 : 0 < M := Finset.prod_pos fun n _ => by positivity
  have hD : ((M : ℝ) * M) ≠ 0 := by positivity
  refine ⟨(range (N + 3)).image fun n => ((M : ℝ) * M) • pt n, ?_, ?_, first_three hD fun n hn => ?_⟩
  · rw [card_image_of_injective _ fun i j h => pt_injective (smul_right_injective E hD h), card_range]
  · intro p hp q hq
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
    obtain ⟨x, hx⟩ : (i + 2) ^ 2 + 1 ∣ M := dvd_prod_of_mem (fun n => (n + 2) ^ 2 + 1) hi
    obtain ⟨y, hy⟩ : (j + 2) ^ 2 + 1 ∣ M := dvd_prod_of_mem (fun n => (n + 2) ^ 2 + 1) hj
    refine ⟨(x : ℤ) * (y : ℤ) *
      (|4 * ((i + 2) * ((j + 2) ^ 2 - 1) - ((i + 2) ^ 2 - 1) * (j + 2))| : ℤ), ?_⟩
    rw [dist_smul₀, Real.norm_of_nonneg (by positivity), dist_pt_eq]
    have ex : (M : ℝ) = ((i + 2) ^ 2 + 1 : ℕ) * x := by exact_mod_cast hx
    have ey : (M : ℝ) = ((j + 2) ^ 2 + 1 : ℕ) * y := by exact_mod_cast hy
    have e : (M : ℝ) * M = (((i + 2) ^ 2 + 1 : ℕ) : ℝ) * x * (((j + 2) ^ 2 + 1 : ℕ) * y) := by
      rw [← ex, ← ey]
    have hi0 : (((i + 2) ^ 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hj0 : (((j + 2) ^ 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [e, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    generalize ((|4 * ((i + 2) * ((j + 2) ^ 2 - 1) - ((i + 2) ^ 2 - 1) * (j + 2))| : ℤ) : ℝ) = w
    generalize (((i + 2) ^ 2 + 1 : ℕ) : ℝ) = u at *
    generalize (((j + 2) ^ 2 + 1 : ℕ) : ℝ) = v at *
    field_simp
  · exact mem_coe.2 (mem_image_of_mem _ (mem_range.2 (by omega)))

/-- The bound at work: a set with whole-number distances that contains the triangle with the sides 3, 4, 5 has at most
126 points. -/
example {S : Set E} (hd : ∀ p ∈ S, ∀ q ∈ S, ∃ n : ℤ, dist p q = n) (h0 : (!₂[0, 0] : E) ∈ S) (h3 : (!₂[3, 0] : E) ∈ S)
    (h4 : (!₂[0, 4] : E) ∈ S) : S.encard ≤ 126 := by
  have h := card_le hd h0 h3 h4 (a := 3) (b := 4) (fun h => ?_)
    (dist_eq_of_sq (by norm_num) (by norm_num) : dist (!₂[0, 0] : E) !₂[3, 0] = 3).le
    (dist_eq_of_sq (by norm_num) (by norm_num) : dist (!₂[0, 0] : E) !₂[0, 4] = 4).le
  · exact_mod_cast h
  · obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := (!₂[0, 0] : E)) (by simp)).1 h
    obtain ⟨r, hr⟩ := hv !₂[3, 0] (by simp)
    obtain ⟨s, hs⟩ := hv !₂[0, 4] (by simp)
    have a0 := congrArg (fun p : E => p 0) hr
    have a1 := congrArg (fun p : E => p 1) hr
    have b0 := congrArg (fun p : E => p 0) hs
    have b1 := congrArg (fun p : E => p 1) hs
    simp at a0 a1 b0 b1
    rcases a1 with h | h <;> simp [h] at a0 b1

end LeanBoard.Anning.Test
