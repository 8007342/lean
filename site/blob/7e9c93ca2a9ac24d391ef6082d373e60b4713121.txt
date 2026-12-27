import LeanBoard.Defs.LightsOut
import LeanBoard.LightsOut.Grids

/-!
# Lights Out: from single presses to sets of presses

The proof in `Defs.lean` and `Grids.lean` works with a **set** of pressed lamps. A player presses one lamp after the
other, and may press a lamp twice. Here we show that this gives the same positions (`canSwitchOff_iff`). Only one thing
counts for each lamp: was it pressed an even or an odd number of times?
-/

open Matrix

namespace LeanBoard.LightsOut.Link

/-- Lit is 1, dark is 0. -/
def toZ {V : Type} (b : V → Bool) : V → ZMod 2 := fun v => boolToZMod (b v)

lemma boolToZMod_eq_one {a : Bool} : boolToZMod a = 1 ↔ a = true := by cases a <;> decide

lemma boolToZMod_eq_zero {a : Bool} : boolToZMod a = 0 ↔ a = false := by cases a <;> decide

/-- Positions with `true` and `false` are the same as positions with 1 and 0. -/
def zEquiv (V : Type) : (V → Bool) ≃ (V → ZMod 2) where
  toFun := toZ
  invFun x v := decide (x v = 1)
  left_inv b := by
    funext v
    simp only [toZ, boolToZMod_eq_one]
    cases b v <;> rfl
  right_inv x := by
    funext v
    simp only [toZ]
    rcases zmod2_eq_zero_or_one (x v) with h | h <;> rw [h] <;> decide

variable {V : Type} [Fintype V] [DecidableEq V]

/-- How often each lamp is in the list, modulo 2. -/
def times (l : List V) : V → ZMod 2 := fun v => (l.count v : ZMod 2)

lemma toZ_press (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Bool) (v : V) :
    toZ (_root_.LightsOut.press G b v) = toZ b + closedAdj G *ᵥ Pi.single v 1 := by
  funext w
  rw [Pi.add_apply, Matrix.mulVec_single_one, Matrix.col_apply, closedAdj_apply]
  simp only [toZ, _root_.LightsOut.press]
  have h : (v = w ∨ G.Adj w v) ↔ (w = v ∨ G.Adj v w) := by rw [G.adj_comm, eq_comm]
  by_cases h1 : w = v ∨ G.Adj v w
  · rw [ite_eq_left h1, ite_eq_left (h.2 h1)]
    cases b w <;> decide
  · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (h.1 h2)), add_zero]

omit [Fintype V] in
lemma times_cons (v : V) (l : List V) : times (v :: l) = Pi.single v 1 + times l := by
  funext w
  simp only [times, Pi.add_apply, List.count_cons, Pi.single_apply, beq_iff_eq]
  by_cases h : v = w
  · subst h; simp [add_comm]
  · simp [h, Ne.symm h]

/-- **The position after a list of presses.** -/
lemma toZ_play (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) :
    ∀ b : V → Bool, toZ (_root_.LightsOut.play G b l) = toZ b + closedAdj G *ᵥ times l := by
  induction l with
  | nil =>
      intro b
      have h : times ([] : List V) = 0 := by funext v; simp [times]
      rw [h, mulVec_zero, add_zero]
      rfl
  | cons v l ih =>
      intro b
      change toZ (_root_.LightsOut.play G (_root_.LightsOut.press G b v) l) = _
      rw [ih, toZ_press, times_cons, mulVec_add, add_assoc]

lemma times_toList (x : V → ZMod 2) : times (support x).toList = x := by
  funext v
  simp only [times]
  rw [List.Nodup.count (Finset.nodup_toList _)]
  simp only [Finset.mem_toList, mem_support]
  rcases zmod2_eq_zero_or_one (x v) with h | h <;> simp [h]

/-- **A player who presses one lamp after the other can reach the same as one who picks a set of lamps.** -/
theorem canSwitchOff_iff (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Bool) :
    _root_.LightsOut.CanSwitchOff G b ↔ CanSwitchOff G (toZ b) := by
  rw [canSwitchOff_iff_exists_mulVec]
  have hz : toZ (fun _ : V => false) = 0 := by funext v; rfl
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨times l, ?_⟩
    have h := toZ_play G l b
    rw [hl, hz] at h
    funext v
    have h1 := congrFun h v
    rw [Pi.zero_apply, Pi.add_apply] at h1
    rw [← zmod2_eq_neg (toZ b v)]
    exact (neg_eq_of_add_eq_zero_right h1.symm).symm
  · rintro ⟨x, hx⟩
    refine ⟨(support x).toList, (zEquiv V).injective ?_⟩
    change toZ (_root_.LightsOut.play G b (support x).toList) = toZ fun _ => false
    rw [toZ_play, times_toList, hx, hz]
    funext v
    exact zmod2_add_self _

lemma board_eq (n : ℕ) : _root_.LightsOut.board n = gridGraph n n := by
  ext p q
  simp only [_root_.LightsOut.board, gridGraph, Fin.ext_iff]
  omega

theorem board_iff (n : ℕ) (b : Fin n × Fin n → Bool) :
    _root_.LightsOut.CanSwitchOff (_root_.LightsOut.board n) b ↔ CanSwitchOff (gridGraph n n) (toZ b) := by
  rw [canSwitchOff_iff]
  have key : ∀ (G H : SimpleGraph (Fin n × Fin n)) (i : DecidableRel G.Adj) (j : DecidableRel H.Adj), G = H →
      ∀ c, (@CanSwitchOff _ _ _ G i c ↔ @CanSwitchOff _ _ _ H j c) := by
    intro G H i j h c
    subst h
    rw [Subsingleton.elim i j]
  exact key _ _ _ _ (board_eq n) _

lemma evenIn_iff {n : ℕ} (b : Fin n × Fin n → Bool) (Q : Finset (Fin n × Fin n)) :
    _root_.LightsOut.EvenIn b Q ↔ Even (Q.filter fun p => toZ b p = 1).card := by
  simp only [_root_.LightsOut.EvenIn, toZ, boolToZMod_eq_one]

theorem all_on (G : SimpleGraph V) [DecidableRel G.Adj] : _root_.LightsOut.CanSwitchOff G fun _ => true :=
  (canSwitchOff_iff G _).2 (sutner_all_ones G)

theorem three (b : Fin 3 × Fin 3 → Bool) : _root_.LightsOut.CanSwitchOff (_root_.LightsOut.board 3) b :=
  (board_iff 3 b).2 (solvable_3x3_all _)

theorem four (b : Fin 4 × Fin 4 → Bool) : _root_.LightsOut.CanSwitchOff (_root_.LightsOut.board 4) b ↔
    ∀ Q ∈ _root_.LightsOut.patterns4, _root_.LightsOut.EvenIn b Q := by
  have e : _root_.LightsOut.patterns4 =
      [quiet4Patterns 0, quiet4Patterns 1, quiet4Patterns 2, quiet4Patterns 3] := by decide +kernel
  rw [board_iff, solvable_4x4_iff, e]
  simp [evenIn_iff, Fin.forall_fin_succ]

theorem five (b : Fin 5 × Fin 5 → Bool) : _root_.LightsOut.CanSwitchOff (_root_.LightsOut.board 5) b ↔
    ∀ Q ∈ _root_.LightsOut.patterns5, _root_.LightsOut.EvenIn b Q := by
  have e : _root_.LightsOut.patterns5 = [quiet5Patterns 0, quiet5Patterns 1] := by decide +kernel
  rw [board_iff, solvable_5x5_iff, e]
  simp [evenIn_iff, Fin.forall_fin_succ]

lemma count_eq (n : ℕ) : Nat.card {b // _root_.LightsOut.CanSwitchOff (_root_.LightsOut.board n) b} =
    Nat.card {b // CanSwitchOff (gridGraph n n) b} :=
  Nat.card_congr ((zEquiv _).subtypeEquiv fun b => board_iff n b)

theorem four_count : Nat.card {b // _root_.LightsOut.CanSwitchOff (_root_.LightsOut.board 4) b} = 4096 := by
  classical
  rw [count_eq, Nat.card_eq_fintype_card]
  convert card_solvable_4x4

theorem five_count : Nat.card {b // _root_.LightsOut.CanSwitchOff (_root_.LightsOut.board 5) b} = 8388608 := by
  classical
  rw [count_eq, Nat.card_eq_fintype_card]
  convert card_solvable_5x5

end LeanBoard.LightsOut.Link
