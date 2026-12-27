import LeanBoard.Defs.Kings
import LeanBoard.Kings.Tournament

/-!
# Kings of a league: from the trusted definitions to the proof

`toTournament` turns a league in the sense of `Defs/Kings.lean` into a `Tournament` of `Tournament.lean`. Then the four
parts of the trusted statement follow. `not_exactly_two` puts the last two parts together: no league has exactly two
kings.
-/

open Kings

namespace LeanBoard.Kings

variable {Team : Type} {beats : Team → Team → Prop}

/-- A league as a `Tournament`. -/
def toTournament (h : IsLeague beats) : Tournament Team where
  beat := beats
  irrefl := h.1
  total a b hab := (h.2 a b hab).imp And.left And.left
  asym a b hab hba := by
    have hne : a ≠ b := fun e => h.1 a (by rw [← e] at hab; exact hab)
    rcases h.2 a b hne with h1 | h1
    · exact h1.2 hba
    · exact h1.2 hab

/-- "King" means the same in both files. -/
lemma isKing_iff (h : IsLeague beats) (k : Team) : _root_.Kings.IsKing beats k ↔ IsKing (toTournament h) k := Iff.rfl

lemma wins_eq [Fintype Team] [DecidableRel beats] (a : Team) :
    wins beats a = (Finset.univ.filter (beats a)).card := by
  rw [wins, ← Set.ncard_coe_finset]
  congr 1
  ext t
  simp

/-- A team with the most wins is a king. -/
theorem king_of_most_wins [Finite Team] (h : IsLeague beats) {k : Team} (hk : ∀ t, wins beats t ≤ wins beats k) :
    _root_.Kings.IsKing beats k := by
  have := Fintype.ofFinite Team
  have : DecidableRel (toTournament h).beat := fun _ _ => Classical.dec _
  have e : ∀ t, wins beats t = (outSet (toTournament h) t).card := fun t => by
    rw [wins, ← Set.ncard_coe_finset]
    congr 1
    ext s
    refine Iff.trans ?_ (@Finset.mem_filter _ _ (_) _ _).symm
    exact (and_iff_right (Finset.mem_univ s)).symm
  exact isKing_of_max_outDeg (toTournament h) fun t => by rw [← e, ← e]; exact hk t

/-- There is a king. -/
theorem exists_king [Finite Team] [Nonempty Team] (h : IsLeague beats) : ∃ k, _root_.Kings.IsKing beats k := by
  obtain ⟨k, hk⟩ := Finite.exists_max (wins beats)
  exact ⟨k, king_of_most_wins h hk⟩

/-- A champion is a king, and the only one. -/
theorem king_iff_of_champion (h : IsLeague beats) {c : Team} (hc : IsChampion beats c) (k : Team) :
    _root_.Kings.IsKing beats k ↔ k = c := by
  constructor
  · intro hk
    by_contra hne
    rcases hk c (Ne.symm hne) with h1 | ⟨m, -, h1⟩
    · exact (toTournament h).asym _ _ h1 (hc k hne)
    · exact (toTournament h).asym _ _ h1 (hc m fun e => h.1 c (by rwa [e] at h1))
  · rintro rfl
    exact fun t ht => Or.inl (hc t ht)

/-- Without a champion there are at least three kings. -/
theorem three_kings [Finite Team] [Nonempty Team] (h : IsLeague beats) (hno : ¬ ∃ c, IsChampion beats c) :
    ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ _root_.Kings.IsKing beats x ∧ _root_.Kings.IsKing beats y ∧
      _root_.Kings.IsKing beats z := by
  have := Fintype.ofFinite Team
  obtain ⟨x, y, z, hxy, hyz, hzx, -, -, hx, hy, hz⟩ := three_kings_of_no_undefeated (toTournament h) fun u => by
    by_contra! hu
    exact hno ⟨u, fun t ht => ((toTournament h).total u t ht.symm).resolve_right (hu t)⟩
  exact ⟨x, y, z, hxy, hyz, hzx, hx, hy, hz⟩

/-- **No league has exactly two kings.** -/
theorem not_exactly_two [Finite Team] (h : IsLeague beats) :
    ¬ ∃ a b, a ≠ b ∧ ∀ k, _root_.Kings.IsKing beats k ↔ k = a ∨ k = b := by
  rintro ⟨a, b, hab, hk⟩
  have : Nonempty Team := ⟨a⟩
  by_cases hc : ∃ c, IsChampion beats c
  · obtain ⟨c, hc⟩ := hc
    have h1 := (king_iff_of_champion h hc a).1 ((hk a).2 (Or.inl rfl))
    have h2 := (king_iff_of_champion h hc b).1 ((hk b).2 (Or.inr rfl))
    exact hab (h1.trans h2.symm)
  · obtain ⟨x, y, z, hxy, hyz, hzx, hx, hy, hz⟩ := three_kings h hc
    rcases (hk x).1 hx with rfl | rfl <;> rcases (hk y).1 hy with rfl | rfl <;> rcases (hk z).1 hz with rfl | rfl <;>
      simp_all

end LeanBoard.Kings
