import LeanBoard.Defs.PegSolitaire
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Peg solitaire: what no jump can change

Colour the holes along the diagonals with three colours: `(r + c) mod 3`. Three holes in a line have three different
colours. So a jump changes the number of pegs of each colour by one, and two of these numbers are always both even or
both odd, or always one even and one odd. The same holds for the other diagonals, `(r + 2 c) mod 3`, which are those
of `r - c`.

Here it is written with signs. A hole has the sign `+1` if it has the colour `i`, and `-1` if not. The product of the
signs of all pegs never changes (`Reach.prod_eq`).
-/

open PegSolitaire

namespace LeanBoard.Solitaire

instance (a b c : ℕ × ℕ) : Decidable (InLine a b c) := by unfold InLine; infer_instance

/-- `+1` on the holes with the colour `i`, and `-1` on the others. `k = 1` and `k = 2` are the two directions of the
diagonals. -/
def mark (k i : ℕ) (h : ℕ × ℕ) : ℤ := if (h.1 + k * h.2) % 3 = i then 1 else -1

lemma mark_line {k i : ℕ} (hk : k = 1 ∨ k = 2) (hi : i < 3) {a b c : ℕ × ℕ} (h : InLine a b c) :
    mark k i a * mark k i b = mark k i c := by
  unfold InLine at h
  unfold mark
  rcases hk with rfl | rfl <;> split_ifs <;> first | rfl | (exfalso; omega)

lemma InLine.ne {a b c : ℕ × ℕ} (h : InLine a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  unfold InLine at h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> omega

lemma prod_jump {B P Q : Finset (ℕ × ℕ)} (g : ℕ × ℕ → ℤ) (hg : ∀ a b c, InLine a b c → g a * g b = g c)
    (h : Jump B P Q) : ∏ x ∈ Q, g x = ∏ x ∈ P, g x := by
  obtain ⟨a, b, c, hl, ha, hb, -, hc, rfl⟩ := h
  rw [Finset.prod_insert (fun h => hc (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))), ← hg a b c hl, mul_assoc,
    Finset.mul_prod_erase _ g (Finset.mem_erase.2 ⟨(InLine.ne hl).1.symm, hb⟩), Finset.mul_prod_erase _ g ha]

theorem Reach.prod_eq {B P Q : Finset (ℕ × ℕ)} (g : ℕ × ℕ → ℤ) (hg : ∀ a b c, InLine a b c → g a * g b = g c)
    (h : Reach B P Q) : ∏ x ∈ Q, g x = ∏ x ∈ P, g x := by
  induction h with
  | start => rfl
  | jump _ hj ih => exact (prod_jump g hg hj).trans ih

/-- The pegs stay on the board. -/
theorem Reach.subset {B P Q : Finset (ℕ × ℕ)} (hP : P ⊆ B) (h : Reach B P Q) : Q ⊆ B := by
  induction h with
  | start => exact hP
  | jump _ hj ih =>
      obtain ⟨a, b, c, -, -, -, hc, -, rfl⟩ := hj
      exact Finset.insert_subset hc (((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans ih)

theorem CanEnd.mem {B : Finset (ℕ × ℕ)} {s q : ℕ × ℕ} (h : CanEnd B s q) : q ∈ B :=
  Reach.subset (Finset.erase_subset _ _) h (Finset.mem_singleton_self q)

/-- What the signs say about the first empty hole and the last peg. -/
theorem CanEnd.mark_eq {B : Finset (ℕ × ℕ)} {s q : ℕ × ℕ} (hs : s ∈ B) (h : CanEnd B s q) :
    ∀ k ∈ [1, 2], ∀ i < 3, mark k i q * mark k i s = ∏ x ∈ B, mark k i x := by
  intro k hk i hi
  have hk' : k = 1 ∨ k = 2 := by simpa using hk
  have h1 := Reach.prod_eq (mark k i) (fun a b c => mark_line hk' hi) h
  rw [Finset.prod_singleton] at h1
  rw [h1, Finset.prod_erase_mul _ _ hs]

/-- On the English board: the rows of the first hole and of the last peg differ by a multiple of 3, and the columns
too. -/
theorem english_only {s q : ℕ × ℕ} (hs : s ∈ english) (h : CanEnd english s q) :
    s.1 % 3 = q.1 % 3 ∧ s.2 % 3 = q.2 % 3 := by
  have key : ∀ s ∈ english, ∀ q ∈ english, (∀ k ∈ [1, 2], ∀ i < 3, mark k i q * mark k i s = 1) →
      s.1 % 3 = q.1 % 3 ∧ s.2 % 3 = q.2 % 3 := by decide +kernel
  have all : ∀ k ∈ [1, 2], ∀ i < 3, ∏ x ∈ english, mark k i x = 1 := by decide +kernel
  exact key s hs q (CanEnd.mem h) fun k hk i hi => (CanEnd.mark_eq hs h k hk i hi).trans (all k hk i hi)

/-- On the French board: exactly one of the row and the column of the first hole is a multiple of 3. The two rows add up
to a multiple of 3, and the two columns too. -/
theorem french_only {s q : ℕ × ℕ} (hs : s ∈ french) (h : CanEnd french s q) :
    ((3 ∣ s.1 ∧ ¬ 3 ∣ s.2) ∨ (¬ 3 ∣ s.1 ∧ 3 ∣ s.2)) ∧ 3 ∣ s.1 + q.1 ∧ 3 ∣ s.2 + q.2 := by
  have key : ∀ s ∈ french, ∀ q ∈ french,
      (∀ k ∈ [1, 2], ∀ i < 3, mark k i q * mark k i s = ∏ x ∈ french, mark k i x) →
      ((3 ∣ s.1 ∧ ¬ 3 ∣ s.2) ∨ (¬ 3 ∣ s.1 ∧ 3 ∣ s.2)) ∧ 3 ∣ s.1 + q.1 ∧ 3 ∣ s.2 + q.2 := by decide +kernel
  exact key s hs q (CanEnd.mem h) (CanEnd.mark_eq hs h)

end LeanBoard.Solitaire
