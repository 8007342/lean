import LeanBoard.LightsOut.Link

/-!
# Attack on Lights Out: tests with single presses

By Claude (Anthropic). The proof is by Antigravity (Google). The tests use the definitions that readers see.
-/

open LightsOut

namespace LightsOutAttack

/-- A press in the corner of the board with 5 rows changes three lamps, one on the edge four, one in the middle five. -/
theorem press_sizes : ([(0, 0), (0, 2), (2, 2)] : List (Fin 5 × Fin 5)).map (fun v =>
    (Finset.univ.filter fun w => press (board 5) (fun _ => false) v w = true).card) = [3, 4, 5] := by decide +kernel

/-- Neighbours are never diagonal, and a row does not go on in the next one. -/
theorem no_wrap : ¬ (board 5).Adj (0, 0) (1, 1) ∧ ¬ (board 5).Adj (0, 4) (1, 0) ∧ (board 5).Adj (0, 4) (1, 4) := by
  decide +kernel

/-- The number of lamps in each pattern. -/
theorem pattern_sizes : patterns4.map Finset.card = [8, 8, 8, 8] ∧ patterns5.map Finset.card = [16, 12] := by
  decide +kernel

/-- One lit lamp at the edge, next to the corner: impossible on both boards. -/
theorem one_lamp : ¬ CanSwitchOff (board 4) (fun p => decide (p = (0, 1))) ∧
    ¬ CanSwitchOff (board 5) (fun p => decide (p = (0, 1))) := by
  constructor
  · rw [LeanBoard.LightsOut.Link.four]
    intro h
    have h1 := h _ (List.mem_cons_self ..)
    revert h1
    unfold EvenIn
    decide +kernel
  · rw [LeanBoard.LightsOut.Link.five]
    intro h
    have h1 := h _ (List.mem_cons_self ..)
    revert h1
    unfold EvenIn
    decide +kernel

/-- Pressing the same lamp twice changes nothing. -/
theorem twice {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Bool) (v : V) :
    play G b [v, v] = b := by
  funext w
  simp only [play, List.foldl, press]
  split_ifs <;> simp

/-- The rule "the lamp itself changes too" matters for part 1. If only the neighbours changed, a single lamp could
never be switched off. -/
theorem itself_matters {V : Type} (P : V → V → Prop) [DecidableRel P] (v : V) (h : ∀ w, ¬ P w v) (l : List V) :
    ∀ b : V → Bool, l.foldl (fun b w => fun x => if P w x then !b x else b x) b v = b v := by
  induction l with
  | nil => exact fun _ => rfl
  | cons w l ih =>
      intro b
      rw [List.foldl_cons, ih]
      exact ite_eq_right (h w)

end LightsOutAttack
