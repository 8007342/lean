import LeanBoard.Kings.Tournament

/-!
# Tests for Tournament Kings

* `cycle3_all_kings`: 3-team rock-paper-scissors cycle — no undefeated player, all 3 are kings.
* `tourney4_champion_unique_king`: 4-team league with undefeated player `0` — `0` is the unique
  king (shows "no undefeated player" is necessary for 3 kings).
* `tourney4_2211_exact_three`: score sequence `(2, 2, 1, 1)` — no undefeated player, **exactly 3**
  kings (`0, 1, 3`; player `2` is NOT a king, showing `3` is sharp).
* `tourney4_2220_exact_three`: score sequence `(2, 2, 2, 0)` — no undefeated player, **exactly 3**
  kings (`0, 1, 2`; player `3` lost every game and is NOT a king).
* `singleton_one_king`: 1-team league has 1 king.
* `two_team_one_king`: 2-team league has 1 king (the winner).
-/

namespace LeanBoard.Kings.Test

/-- 3-team cycle: `0 → 1 → 2 → 0`. -/
def cycle3 : Tournament (Fin 3) where
  beat u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  irrefl := by decide
  total := by decide
  asym := by decide

theorem cycle3_all_kings :
    (∀ u : Fin 3, ∃ v, cycle3.beat v u) ∧ ∀ u : Fin 3, IsKing cycle3 u := by
  refine ⟨fun u => ?_, fun u v hvu => ?_⟩
  · fin_cases u
    · exact ⟨2, by simp [cycle3]⟩
    · exact ⟨0, by simp [cycle3]⟩
    · exact ⟨1, by simp [cycle3]⟩
  · fin_cases u <;> fin_cases v <;> simp_all [cycle3]

/-- 4-team league with undefeated champion `0`: `0` beats `1, 2, 3`, and `1 → 2 → 3 → 1`. -/
def tourney4Champ : Tournament (Fin 4) where
  beat u v := u = 0 ∧ v ≠ 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
  irrefl := by decide
  total := by decide
  asym := by decide

theorem tourney4_champion_unique_king :
    IsKing tourney4Champ 0 ∧ ∀ u : Fin 4, u ≠ 0 → ¬ IsKing tourney4Champ u := by
  refine ⟨isKing_of_undefeated tourney4Champ (fun v hv => Or.inl ⟨rfl, hv⟩), fun u hu hk => ?_⟩
  rcases hk 0 hu.symm with h1 | ⟨w, hw1, hw2⟩
  · simp [tourney4Champ] at h1
  · fin_cases u <;> fin_cases w <;> simp [tourney4Champ] at hu hw1 hw2

/-- 4-team league with score sequence `(2, 2, 1, 1)`:
`0 → 1, 2`; `1 → 2, 3`; `2 → 3`; `3 → 0`. -/
def tourney4_2211 : Tournament (Fin 4) where
  beat u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ v = 3) ∨
    (u = 3 ∧ v = 0)
  irrefl := by decide
  total := by decide
  asym := by decide

theorem tourney4_2211_exact_three :
    (∀ u : Fin 4, ∃ v, tourney4_2211.beat v u) ∧
    IsKing tourney4_2211 0 ∧ IsKing tourney4_2211 1 ∧ IsKing tourney4_2211 3 ∧
    ¬ IsKing tourney4_2211 2 := by
  refine ⟨fun u => ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases u
    · exact ⟨3, by simp [tourney4_2211]⟩
    · exact ⟨0, by simp [tourney4_2211]⟩
    · exact ⟨0, by simp [tourney4_2211]⟩
    · exact ⟨1, by simp [tourney4_2211]⟩
  · intro v hv; fin_cases v <;> simp_all [tourney4_2211]
  · intro v hv; fin_cases v <;> simp_all [tourney4_2211]
  · intro v hv; fin_cases v <;> simp_all [tourney4_2211]
  · intro hk
    rcases hk 1 (by decide) with h1 | ⟨w, hw1, hw2⟩
    · simp [tourney4_2211] at h1
    · fin_cases w <;> simp [tourney4_2211] at hw1 hw2

/-- 4-team league with score sequence `(2, 2, 2, 0)`: `0 → 1 → 2 → 0`, all beat `3`. -/
def tourney4_2220 : Tournament (Fin 4) where
  beat u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u ≠ 3 ∧ v = 3)
  irrefl := by decide
  total := by decide
  asym := by decide

theorem tourney4_2220_exact_three :
    (∀ u : Fin 4, ∃ v, tourney4_2220.beat v u) ∧
    IsKing tourney4_2220 0 ∧ IsKing tourney4_2220 1 ∧ IsKing tourney4_2220 2 ∧
    ¬ IsKing tourney4_2220 3 := by
  refine ⟨fun u => ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases u
    · exact ⟨2, by simp [tourney4_2220]⟩
    · exact ⟨0, by simp [tourney4_2220]⟩
    · exact ⟨1, by simp [tourney4_2220]⟩
    · exact ⟨0, by simp [tourney4_2220]⟩
  · intro v hv; fin_cases v <;> simp_all [tourney4_2220]
  · intro v hv; fin_cases v <;> simp_all [tourney4_2220]
  · intro v hv; fin_cases v <;> simp_all [tourney4_2220]
  · intro hk
    rcases hk 0 (by decide) with h1 | ⟨w, hw1, _⟩
    · simp [tourney4_2220] at h1
    · fin_cases w <;> simp [tourney4_2220] at hw1

/-- Singleton tournament: the lone player is vacuously a king. -/
def singletonT : Tournament (Fin 1) where
  beat _ _ := False
  irrefl _ h := h
  total u v h := absurd (Subsingleton.elim u v) h
  asym _ _ h := h.elim

theorem singleton_one_king : IsKing singletonT 0 :=
  fun v hv => absurd (Subsingleton.elim v 0) hv

/-- Two-player tournament: `0` beats `1`, so `0` is the unique king. -/
def twoT : Tournament (Fin 2) where
  beat u v := u = 0 ∧ v = 1
  irrefl := by decide
  total := by decide
  asym := by decide

theorem two_team_one_king : IsKing twoT 0 ∧ ¬ IsKing twoT 1 := by
  refine ⟨isKing_of_undefeated twoT (fun v hv => by fin_cases v <;> simp_all [twoT]), fun hk => ?_⟩
  rcases hk 0 (by decide) with h1 | ⟨w, hw1, _⟩
  · simp [twoT] at h1
  · fin_cases w <;> simp [twoT] at hw1

end LeanBoard.Kings.Test
