import LeanBoard.Defs.Dominoes
import LeanBoard.Gomory.Main

/-!
# Dominoes: the readable statement, and four missing squares

* `three`: the theorem of `Main.lean` with the definitions that readers see.
* `four`: on every board with an even number of squares, except 2 by 2, four missing squares can make it impossible,
  although as many dark as light squares are left.
-/

open Dominoes

namespace LeanBoard.Gomory.Link

lemma covered_iff (R : Finset (ℕ × ℕ)) : Covered R ↔ DominoTileable R :=
  exists_congr fun _ => isDominoTiling_iff_existsUnique.symm

lemma sameNumber_iff (R : Finset (ℕ × ℕ)) : SameNumber R ↔ Balanced R := by
  unfold SameNumber Balanced
  simp only [Nat.even_iff, Nat.mod_two_not_eq_zero]

theorem three {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {S : Finset (ℕ × ℕ)} (hS : S ⊆ Dominoes.board m n) (h3 : S.card ≤ 3) :
    Covered (Dominoes.board m n \ S) ↔ SameNumber (Dominoes.board m n \ S) := by
  rw [covered_iff, sameNumber_iff]
  exact domino_at_most_three hm hn hS h3

/-- A corner without its two neighbours cannot be covered. -/
theorem corner {R : Finset (ℕ × ℕ)} (h0 : (0, 0) ∈ R) (h1 : (0, 1) ∉ R) (h2 : (1, 0) ∉ R) : ¬ Covered R := by
  rintro ⟨T, hd, hs, hu⟩
  obtain ⟨D, ⟨hD, h⟩, -⟩ := hu _ h0
  obtain ⟨r, c, rfl | rfl⟩ := hd D hD
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ c = 0 := by omega
    exact h1 (hs _ hD (by simp))
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ c = 0 := by omega
    exact h2 (hs _ hD (by simp))

/-- Take away two dark and two light squares from a board with an even number of squares: the numbers stay equal. -/
lemma sameNumber_sdiff {m n : ℕ} (he : Even (m * n)) {S : Finset (ℕ × ℕ)} (hS : S ⊆ Dominoes.board m n)
    (h0 : (S.filter fun x => (x.1 + x.2) % 2 = 0).card = 2) (h1 : (S.filter fun x => (x.1 + x.2) % 2 = 1).card = 2) :
    SameNumber (Dominoes.board m n \ S) := by
  have key : ∀ i, ((Dominoes.board m n \ S).filter fun x => (x.1 + x.2) % 2 = i).card =
      ((Dominoes.board m n).filter fun x => (x.1 + x.2) % 2 = i).card -
        (S.filter fun x => (x.1 + x.2) % 2 = i).card := by
    intro i
    rw [← Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hS)]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have h2 := board_parity_counts m n
  simp only [Nat.even_iff, Nat.mod_two_not_eq_zero] at h2
  unfold SameNumber
  rw [key, key, h0, h1]
  have h3 : ((Dominoes.board m n).filter fun x => (x.1 + x.2) % 2 = 0).card = (m * n + 1) / 2 := h2.1
  have h4 : ((Dominoes.board m n).filter fun x => (x.1 + x.2) % 2 = 1).card = m * n / 2 := h2.2
  rw [h3, h4]
  obtain ⟨t, ht⟩ := he
  omega

theorem four {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (he : Even (m * n)) (h4 : m * n ≠ 4) :
    ∃ S ⊆ Dominoes.board m n, S.card = 4 ∧ SameNumber (Dominoes.board m n \ S) ∧
      ¬ Covered (Dominoes.board m n \ S) := by
  have h5 : 3 ≤ n ∨ 3 ≤ m := by
    by_contra! h
    obtain ⟨rfl, rfl⟩ : m = 2 ∧ n = 2 := by omega
    exact h4 rfl
  have h6 : ∀ x : ℕ × ℕ, x ∈ Dominoes.board m n ↔ x.1 < m ∧ x.2 < n := fun x => by simp [Dominoes.board]
  rcases h5 with h5 | h5
  · have hS : ({(0, 1), (1, 0), (1, 1), (0, 2)} : Finset (ℕ × ℕ)) ⊆ Dominoes.board m n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [h6]
      rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> dsimp only <;> omega
    refine ⟨_, hS, by decide, sameNumber_sdiff he hS (by decide) (by decide), corner ?_ (by simp) (by simp)⟩
    rw [Finset.mem_sdiff, h6]
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by decide⟩
  · have hS : ({(0, 1), (1, 0), (1, 1), (2, 0)} : Finset (ℕ × ℕ)) ⊆ Dominoes.board m n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [h6]
      rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> dsimp only <;> omega
    refine ⟨_, hS, by decide, sameNumber_sdiff he hS (by decide) (by decide), corner ?_ (by simp) (by simp)⟩
    rw [Finset.mem_sdiff, h6]
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by decide⟩

end LeanBoard.Gomory.Link
