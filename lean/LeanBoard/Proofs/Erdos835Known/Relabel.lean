import LeanBoard.Proofs.Erdos835Known.Basic

/-!
Paper proof. Let `p` permute the points, acting as `α` on the left half and `β` on the right half
(`p = finSumFinEquiv.symm.trans ((Equiv.sumCongr α β).trans finSumFinEquiv)`), and take
`g B = f (B.map p)`. `g` is large: extensions of `T` by `x` correspond to extensions of `T.map p`
by `p x`. And `(exch k i j).map p = exch k (α i) (β j)`, because `p` fixes the left half as a set.
Mathlib: `finSumFinEquiv`, `Equiv.sumCongr`, `Finset.map_insert`, `Finset.map_erase`,
`Finset.card_map`, `Equiv.existsUnique_congr`.
-/

open Finset

namespace Erdos835

theorem IsLarge.relabel {k : ℕ} {f : Finset (Fin (k + k)) → Fin (k + 1)}
    (hf : IsLarge (k + k) k f) (α β : Equiv.Perm (Fin k)) :
    ∃ g : Finset (Fin (k + k)) → Fin (k + 1), IsLarge (k + k) k g ∧
      ∀ i j, g (exch k i j) = f (exch k (α i) (β j)) := by
  sorry

end Erdos835
