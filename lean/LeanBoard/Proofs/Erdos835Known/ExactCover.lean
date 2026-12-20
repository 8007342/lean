import LeanBoard.Proofs.Erdos835Known.Basic

/-!
Paper proof. Let `C` be the colouring and put `f B = C ⟨B, _⟩` if `#B = k`, anything otherwise.
Fix `T` with `#T = k - 1`. The `k + 1` sets `T ∪ {x}`, `x ∉ T`, are `k`-sets, and two different ones
meet exactly in `T`, so they are adjacent and get different colours. Thus `x ↦ f (T ∪ {x})` is an
injection from the `k + 1` points of `Tᶜ` to `Fin (k + 1)`, hence a bijection: every colour `c`
occurs for exactly one `x`.
Mathlib: `SimpleGraph.Coloring.valid`, `Finset.card_compl`, `Fintype.bijective_iff_injective_and_card`,
`Finset.card_insert_of_notMem`.
-/

open Finset SimpleGraph

namespace Erdos835

theorem exists_isLarge (k : ℕ) (hk : 1 ≤ k) (h : (J(2 * k, k)).Colorable (k + 1)) :
    ∃ f : Finset (Fin (2 * k)) → Fin (k + 1), IsLarge (2 * k) k f := by
  sorry

end Erdos835
