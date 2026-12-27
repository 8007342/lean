import LeanBoard.Gomory.Main

/-!
# Tests for the Generalized Gomory Domino Theorem

* Four missing squares can fail (balanced yet isolated corner): `2 × 3` and `4 × 4`.
* Side `1` fails with two opposite-colour missing squares: `1 × 4` minus `{(0, 1), (0, 2)}`.
* Classic mutilated `8 × 8` chessboard (two opposite corners) cannot be tiled.
* Positive witnesses beyond `7`: `8 × 8` (2 missing), `9 × 9` (3 missing), `5 × 9` (3 missing).
* Hostile checks: `IsDomino` rejects diagonal `{(0, 0), (1, 1)}` and gap `{(0, 0), (0, 2)}`.
-/

namespace LeanBoard.Gomory.Test

private lemma isolated_not_tileable {R : Finset Square} {p : Square}
    (hp : p ∈ R) (hisol : ∀ q ∈ R, q ≠ p →
      ¬ ((p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
         (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)))) :
    ¬ DominoTileable R := by
  rintro ⟨T, hT⟩
  rw [isDominoTiling_iff_existsUnique] at hT
  obtain ⟨hdom, hsub, huniq⟩ := hT
  obtain ⟨D, ⟨hDT, hpD⟩, _⟩ := huniq p hp
  rcases hdom D hDT with ⟨r, c, h | h⟩ <;> subst h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hpD
    rcases hpD with rfl | rfl
    · exact hisol (r, c + 1) (hsub _ hDT (by simp)) (by simp) (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact hisol (r, c) (hsub _ hDT (by simp)) (by simp) (Or.inl ⟨rfl, Or.inr rfl⟩)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hpD
    rcases hpD with rfl | rfl
    · exact hisol (r + 1, c) (hsub _ hDT (by simp)) (by simp) (Or.inr ⟨rfl, Or.inl rfl⟩)
    · exact hisol (r, c) (hsub _ hDT (by simp)) (by simp) (Or.inr ⟨rfl, Or.inr rfl⟩)

theorem four_missing_fail_2x3 :
    Balanced (board 2 3 \ {(0, 1), (1, 0), (0, 2), (1, 1)}) ∧
    ¬ DominoTileable (board 2 3 \ {(0, 1), (1, 0), (0, 2), (1, 1)}) := by
  refine ⟨by unfold Balanced; decide +kernel, isolated_not_tileable (p := (0, 0)) (by decide +kernel) ?_⟩
  decide +kernel

theorem four_missing_fail_4x4 :
    Balanced (board 4 4 \ {(0, 1), (1, 0), (2, 2), (3, 3)}) ∧
    ¬ DominoTileable (board 4 4 \ {(0, 1), (1, 0), (2, 2), (3, 3)}) := by
  refine ⟨by unfold Balanced; decide +kernel, isolated_not_tileable (p := (0, 0)) (by decide +kernel) ?_⟩
  decide +kernel

theorem one_by_four_fail :
    Balanced (board 1 4 \ {(0, 1), (0, 2)}) ∧
    ¬ DominoTileable (board 1 4 \ {(0, 1), (0, 2)}) := by
  refine ⟨by unfold Balanced; decide +kernel, isolated_not_tileable (p := (0, 0)) (by decide +kernel) ?_⟩
  decide +kernel

theorem mutilated_8x8_fail :
    ¬ DominoTileable (board 8 8 \ {(0, 0), (7, 7)}) := by
  intro h
  have hb := balanced_of_dominoTileable h
  unfold Balanced at hb
  revert hb
  decide +kernel

theorem ok_8x8_two : DominoTileable (board 8 8 \ {(0, 0), (7, 6)}) :=
  gomory_two_missing (by norm_num) (by norm_num) ⟨32, rfl⟩
    (by simp) (by simp) (by decide) (by decide)

theorem ok_9x9_three : DominoTileable (board 9 9 \ {(3, 5), (7, 7), (1, 2)}) :=
  odd_three_missing (by norm_num) (by norm_num) ⟨4, rfl⟩ ⟨4, rfl⟩
    (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    ⟨4, rfl⟩ ⟨7, rfl⟩ (by simp [Nat.even_iff])

theorem ok_5x9_three : DominoTileable (board 5 9 \ {(0, 0), (2, 4), (4, 7)}) :=
  odd_three_missing (by norm_num) (by norm_num) ⟨2, rfl⟩ ⟨4, rfl⟩
    (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    ⟨0, rfl⟩ ⟨3, rfl⟩ (by simp [Nat.even_iff])

theorem hostile_not_domino_diag : ¬ IsDomino {(0, 0), (1, 1)} := by
  rintro ⟨r, c, h | h⟩ <;>
    simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at h
  · have h1 := (h (0, 0)).1 (Or.inl rfl)
    have h2 := (h (1, 1)).1 (Or.inr rfl)
    simp only [Prod.mk.injEq] at h1 h2; omega
  · have h1 := (h (0, 0)).1 (Or.inl rfl)
    have h2 := (h (1, 1)).1 (Or.inr rfl)
    simp only [Prod.mk.injEq] at h1 h2; omega

theorem hostile_not_domino_gap : ¬ IsDomino {(0, 0), (0, 2)} := by
  rintro ⟨r, c, h | h⟩ <;>
    simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at h
  · have h1 := (h (0, 0)).1 (Or.inl rfl)
    have h2 := (h (0, 2)).1 (Or.inr rfl)
    simp only [Prod.mk.injEq] at h1 h2; omega
  · have h1 := (h (0, 0)).1 (Or.inl rfl)
    have h2 := (h (0, 2)).1 (Or.inr rfl)
    simp only [Prod.mk.injEq] at h1 h2; omega

end LeanBoard.Gomory.Test
