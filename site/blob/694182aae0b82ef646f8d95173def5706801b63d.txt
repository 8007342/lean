import Mathlib

/-!
# Definition: a league, its kings, and the number of wins

Trusted: this file's hash is in `lean/statements.lock`. Written for this project. Tests in
`LeanBoard/Kings/Attack.lean`.

`Team` is the collection of all teams. `beats a b` says that team `a` has beaten team `b`.
-/

namespace Kings

/-- Every two different teams have played once, and nobody drew: one of the two has beaten the other, and not the other
way round. And no team has beaten itself. -/
def IsLeague {Team : Type} (beats : Team → Team → Prop) : Prop :=
  (∀ a, ¬ beats a a) ∧ ∀ a b, a ≠ b → (beats a b ∧ ¬ beats b a) ∨ (beats b a ∧ ¬ beats a b)

/-- Team `k` is a king: for every other team `t`, either `k` has beaten `t`, or `k` has beaten some team `m` that has
beaten `t`. -/
def IsKing {Team : Type} (beats : Team → Team → Prop) (k : Team) : Prop :=
  ∀ t, t ≠ k → beats k t ∨ ∃ m, beats k m ∧ beats m t

/-- Team `c` is a champion: it has beaten every other team. -/
def IsChampion {Team : Type} (beats : Team → Team → Prop) (c : Team) : Prop :=
  ∀ t, t ≠ c → beats c t

/-- The number of wins of team `a`: how many teams it has beaten. (`ncard` counts the elements of a finite set.) -/
noncomputable def wins {Team : Type} (beats : Team → Team → Prop) (a : Team) : ℕ :=
  {t | beats a t}.ncard

end Kings
