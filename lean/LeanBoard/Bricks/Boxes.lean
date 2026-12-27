import LeanBoard.Bricks.Harmonic

/-!
# Boxes that can be filled

* `fills_of_multiple`: a multiple of the brick can be filled. All bricks lie the same way.
* `exists_box`: let `u` and `v` be two sides of the brick, neither dividing the other. In the plane, `u` bricks fill a
  strip of `u` by `u * v`, and `v` bricks, turned, fill a strip of `v` by `u * v`. Both together are a box of `u + v`
  by `u * v`. In the other directions the box is one brick thick. This box is not a multiple of the brick.
* `harmonic_iff`: the two halves together.
-/

open Bricks Finset

namespace LeanBoard.Bricks

variable {n : ℕ}

/-- To fill a box, it is enough to name for each cell `x` a brick `β x` that contains it, so that all cells of one brick
name the same brick. -/
lemma fills_of {a A : Fin n → ℕ} (β : (Fin n → ℕ) → Finset (Fin n → ℕ))
    (h1 : ∀ x, (∀ i, x i < A i) → IsBrick a (β x) ∧ x ∈ β x)
    (h2 : ∀ x, (∀ i, x i < A i) → ∀ y ∈ β x, (∀ i, y i < A i) ∧ β y = β x) : Fills a A := by
  classical
  refine ⟨(box A).image β, fun B hB => ?_, fun B hB y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hB
    exact (h1 x (mem_box.1 hx)).1
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hB
    exact (h2 x (mem_box.1 hx) y hy).1
  · refine ⟨β x, ⟨mem_image_of_mem β (mem_box.2 hx), (h1 x hx).2⟩, ?_⟩
    rintro B ⟨hB, hxB⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hB
    exact ((h2 y (mem_box.1 hy) x hxB).2).symm

lemma div_block {s x y : ℕ} (h1 : s * (x / s) ≤ y) (h2 : y < s * (x / s) + s) : y / s = x / s := by
  have hs : 0 < s := by omega
  refine le_antisymm (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hs).2 ?_)) ((Nat.le_div_iff_mul_le hs).2 ?_)
  · rw [Nat.succ_mul, mul_comm]; exact h2
  · rw [mul_comm]; exact h1

lemma mem_block {s : ℕ} (hs : 0 < s) (x : ℕ) : s * (x / s) ≤ x ∧ x < s * (x / s) + s :=
  ⟨Nat.mul_div_le x s, by have := Nat.lt_mul_div_succ x hs; rwa [Nat.mul_succ] at this⟩

lemma block_lt {s x A : ℕ} (hd : s ∣ A) (hx : x < A) : s * (x / s) + s ≤ A := by
  obtain ⟨k, rfl⟩ := hd
  have : x / s < k := Nat.div_lt_of_lt_mul hx
  calc s * (x / s) + s = s * (x / s + 1) := by ring
    _ ≤ s * k := Nat.mul_le_mul_left s this

/-- A multiple of the brick can be filled. -/
theorem fills_of_multiple {a A : Fin n → ℕ} (ha : ∀ i, 0 < a i) (h : IsMultiple a A) : Fills a A := by
  obtain ⟨σ, hσ⟩ := h
  refine fills_of (fun x => cells (fun i => a (σ i) * (x i / a (σ i))) (a ∘ σ))
    (fun x _ => ⟨isBrick_iff.2 ⟨σ, _, rfl⟩, mem_cells.2 fun i => mem_block (ha _) (x i)⟩) fun x hx y hy => ?_
  rw [mem_cells] at hy
  refine ⟨fun i => lt_of_lt_of_le (hy i).2 (block_lt (hσ i) (hx i)), ?_⟩
  congr 1
  funext i
  rw [div_block (hy i).1 (hy i).2]

/-- The box for two sides `a i` and `a j`: their sum in the direction `i`, their product in the direction `j`, and the
sides of the brick in the other directions. -/
def special (a : Fin n → ℕ) (i j : Fin n) : Fin n → ℕ :=
  fun k => if k = i then a i + a j else if k = j then a i * a j else a k

lemma special_fills {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) {i j : Fin n} (hij : i ≠ j) : Fills a (special a i j) := by
  classical
  have hu := ha i
  have hv := ha j
  -- the first strip, and the second one with the bricks turned
  let c1 : ℕ → Finset (Fin n → ℕ) := fun t =>
    cells (fun k => if k = j then a j * t else 0) (a ∘ (1 : Equiv.Perm (Fin n)))
  let c2 : ℕ → Finset (Fin n → ℕ) := fun t =>
    cells (fun k => if k = i then a i else if k = j then a i * t else 0) (a ∘ Equiv.swap i j)
  have m1 : ∀ t x, x ∈ c1 t ↔ x i < a i ∧ (a j * t ≤ x j ∧ x j < a j * t + a j) ∧ ∀ k, k ≠ i → k ≠ j → x k < a k := by
    intro t x
    simp only [c1, mem_cells, Function.comp, Equiv.Perm.one_apply]
    constructor
    · intro h
      refine ⟨by simpa [hij] using h i, by simpa using h j, fun k _ hk => by simpa [hk] using h k⟩
    · rintro ⟨h1, h2, h3⟩ k
      by_cases e1 : k = j
      · subst e1; simpa using h2
      · by_cases e2 : k = i
        · subst e2; simpa [e1] using h1
        · simpa [e1] using h3 k e2 e1
  have m2 : ∀ t x, x ∈ c2 t ↔ (a i ≤ x i ∧ x i < a i + a j) ∧ (a i * t ≤ x j ∧ x j < a i * t + a i) ∧
      ∀ k, k ≠ i → k ≠ j → x k < a k := by
    intro t x
    simp only [c2, mem_cells, Function.comp]
    constructor
    · intro h
      refine ⟨by simpa using h i, by simpa [hij.symm] using h j, fun k h1 h2 => ?_⟩
      simpa [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2] using h k
    · rintro ⟨h1, h2, h3⟩ k
      by_cases e1 : k = i
      · subst e1; simpa using h1
      · by_cases e2 : k = j
        · subst e2; simpa [e1] using h2
        · simpa [e1, e2, Equiv.swap_apply_of_ne_of_ne e1 e2] using h3 k e1 e2
  have mb : ∀ x : Fin n → ℕ, (∀ k, x k < special a i j k) ↔
      x i < a i + a j ∧ x j < a i * a j ∧ ∀ k, k ≠ i → k ≠ j → x k < a k := by
    intro x
    constructor
    · intro h
      exact ⟨by simpa [special] using h i, by simpa [special, hij.symm] using h j,
        fun k h1 h2 => by simpa [special, h1, h2] using h k⟩
    · rintro ⟨h1, h2, h3⟩ k
      by_cases e1 : k = i
      · subst e1; simpa [special] using h1
      · by_cases e2 : k = j
        · subst e2; simpa [special, e1] using h2
        · simpa [special, e1, e2] using h3 k e1 e2
  refine fills_of (fun x => if x i < a i then c1 (x j / a j) else c2 (x j / a i)) (fun x hx => ?_) fun x hx y hy => ?_
  · obtain ⟨h1, h2, h3⟩ := (mb x).1 hx
    by_cases h : x i < a i
    · simp only [h, ↓reduceIte]
      exact ⟨isBrick_iff.2 ⟨_, _, rfl⟩, (m1 _ _).2 ⟨h, mem_block hv _, h3⟩⟩
    · simp only [h, ↓reduceIte]
      exact ⟨isBrick_iff.2 ⟨_, _, rfl⟩, (m2 _ _).2 ⟨⟨by omega, h1⟩, mem_block hu _, h3⟩⟩
  · obtain ⟨h1, h2, h3⟩ := (mb x).1 hx
    by_cases h : x i < a i
    · simp only [h, ↓reduceIte] at hy ⊢
      obtain ⟨g1, g2, g3⟩ := (m1 _ _).1 hy
      refine ⟨(mb y).2 ⟨by omega, lt_of_lt_of_le g2.2 (block_lt (Dvd.intro_left _ rfl) h2), g3⟩, ?_⟩
      simp only [g1, ↓reduceIte, div_block g2.1 g2.2]
    · simp only [h, ↓reduceIte] at hy ⊢
      obtain ⟨g1, g2, g3⟩ := (m2 _ _).1 hy
      refine ⟨(mb y).2 ⟨g1.2, lt_of_lt_of_le g2.2 (block_lt (Dvd.intro _ rfl) h2), g3⟩, ?_⟩
      have g4 : ¬ y i < a i := by omega
      simp only [g4, ↓reduceIte, div_block g2.1 g2.2]

/-- If neither of the two sides divides the other, this box is not a multiple. Suppose the sides are matched. Start at
the side `a i + a j` of the box. A side of the brick divides it. If it is neither `a i` nor `a j`, then the box has
the same side, and the next side of the brick divides that one, and so on. The matching is a permutation, so this
comes back to `a i` at some time. So `a i` or `a j` divides `a i + a j`, and then one divides the other. -/
lemma special_not_multiple {a : Fin n → ℕ} {i j : Fin n} (h1 : ¬ a i ∣ a j) (h2 : ¬ a j ∣ a i) :
    ¬ IsMultiple a (special a i j) := by
  rintro ⟨σ, hσ⟩
  have key : ∀ t : ℕ, (a i ∣ a i + a j ∨ a j ∣ a i + a j) ∨ a ((σ ^ (t + 1)) i) ∣ a i + a j := by
    intro t
    induction t with
    | zero => exact Or.inr (by simpa [special] using hσ i)
    | succ t ih =>
        refine ih.elim Or.inl fun h => ?_
        by_cases e1 : (σ ^ (t + 1)) i = i
        · rw [e1] at h; exact Or.inl (Or.inl h)
        · by_cases e2 : (σ ^ (t + 1)) i = j
          · rw [e2] at h; exact Or.inl (Or.inr h)
          · refine Or.inr (Dvd.dvd.trans ?_ h)
            have h3 := hσ ((σ ^ (t + 1)) i)
            rw [pow_succ' σ (t + 1), Equiv.Perm.mul_apply]
            simpa [special, e1, e2] using h3
  have h3 := key (orderOf σ - 1)
  rw [Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one, Equiv.Perm.one_apply] at h3
  rcases h3 with (h | h) | h
  · exact h1 ((Nat.dvd_add_right (dvd_refl _)).1 h)
  · exact h2 ((Nat.dvd_add_left (dvd_refl _)).1 h)
  · exact h1 ((Nat.dvd_add_right (dvd_refl _)).1 h)

/-- **A brick that is not harmonic fills some box that is not a multiple of it.** -/
theorem exists_box {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) (h : ¬ Harmonic a) :
    ∃ A : Fin n → ℕ, (∀ i, 0 < A i) ∧ Fills a A ∧ ¬ IsMultiple a A := by
  unfold Harmonic at h
  push Not at h
  obtain ⟨i, j, h1, h2⟩ := h
  have hij : i ≠ j := fun e => h1 (e ▸ dvd_refl _)
  refine ⟨special a i j, fun k => ?_, special_fills ha hij, special_not_multiple h1 h2⟩
  unfold special
  split_ifs
  · exact Nat.add_pos_left (ha i) _
  · exact Nat.mul_pos (ha i) (ha j)
  · exact ha k

theorem fills_iff {a A : Fin n → ℕ} (ha : ∀ i, 0 < a i) (hA : ∀ i, 0 < A i) (hh : Harmonic a) :
    Fills a A ↔ IsMultiple a A := ⟨multiple_of_fills ha hA hh, fills_of_multiple ha⟩

/-- **A brick is harmonic exactly if every box that it fills is a multiple of it.** -/
theorem harmonic_iff {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) :
    Harmonic a ↔ ∀ A : Fin n → ℕ, (∀ i, 0 < A i) → Fills a A → IsMultiple a A := by
  refine ⟨fun hh A hA => multiple_of_fills ha hA hh, fun h => ?_⟩
  by_contra hn
  obtain ⟨A, hA, h1, h2⟩ := exists_box ha hn
  exact h2 (h A hA h1)

end LeanBoard.Bricks
