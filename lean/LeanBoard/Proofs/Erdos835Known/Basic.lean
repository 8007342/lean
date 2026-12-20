import LeanBoard.Defs.Johnson

/-!
# Shared definitions for Erdős 835, 3 ≤ k ≤ 8 (no lemma here)
-/

open Finset

namespace Erdos835

/-- The `k`-sets satisfying `D` form a Steiner system `S(k-1, k, n)`: every `(k-1)`-set extends to
exactly one of them. (`D` may take any value on sets of other sizes.) -/
def IsDesign (n k : ℕ) (D : Finset (Fin n) → Prop) : Prop :=
  ∀ T : Finset (Fin n), #T + 1 = k → ∃! x, x ∉ T ∧ D (insert x T)

/-- `f` colours the `k`-sets with `k+1` colours and every colour class is a Steiner system. -/
def IsLarge (n k : ℕ) (f : Finset (Fin n) → Fin (k + 1)) : Prop :=
  ∀ c, IsDesign n k (fun B => f B = c)

/-- The left half of the `k + k` points. -/
def leftHalf (k : ℕ) : Finset (Fin (k + k)) := univ.image (Fin.castAdd k)

/-- The left half with its `i`-th point replaced by the `j`-th point of the right half. -/
def exch (k : ℕ) (i j : Fin k) : Finset (Fin (k + k)) :=
  insert (Fin.natAdd k j) ((leftHalf k).erase (Fin.castAdd k i))

end Erdos835
