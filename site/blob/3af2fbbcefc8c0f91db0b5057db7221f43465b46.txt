import LeanBoard.Proofs.Erdos835Known.Checker

/-!
Two disjoint Steiner systems `S(3, 4, 8)` cannot exchange the left half with relative cycle
type 2+2. Paper proof: a finite refutation tree, found by a Rust search and checked by the kernel
(`refute` in `Checker`). The left half is the mask 15; the 4 starting blocks of `D` and of `E`
are the sets `exch` named in the hypotheses, written as masks.
-/

open Finset

namespace Erdos835

/-- The refutation tree. -/
def cert22 : Cert :=
  (.split false 204 (.done true 76) (.done false 76))

theorem cert22_ok : refute (4 + 4) 4 [30, 45, 75, 135]
    [46, 29, 139, 71] cert22 = true := by
  decide +kernel

theorem no_type22 {D E : Finset (Fin (4 + 4)) → Prop} (hD : IsDesign (4 + 4) 4 D)
    (hE : IsDesign (4 + 4) 4 E) (hDE : ∀ B, D B → ¬ E B) (h : ∀ i, D (exch 4 i i))
    (h' : ∀ i, E (exch 4 i ((![1, 0, 3, 2] : Fin 4 → Fin 4) i))) : False := by
  refine refute_sound hD hE hDE _ _ _ ?_ ?_ cert22_ok
  · have key : ∀ m ∈ ([30, 45, 75, 135] : List ℕ), ∃ i, decode (4 + 4) m = exch 4 i i := by
      decide +kernel
    intro m hm
    obtain ⟨i, hi⟩ := key m hm
    exact hi ▸ h i
  · have key : ∀ m ∈ ([46, 29, 139, 71] : List ℕ),
        ∃ i, decode (4 + 4) m = exch 4 i ((![1, 0, 3, 2] : Fin 4 → Fin 4) i) := by
      decide +kernel
    intro m hm
    obtain ⟨i, hi⟩ := key m hm
    exact hi ▸ h' i

end Erdos835
