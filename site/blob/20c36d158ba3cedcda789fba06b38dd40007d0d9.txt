import LeanBoard.Proofs.Erdos835Known.Basic

/-!
A checker for small refutation trees about two disjoint Steiner systems `D`, `E`.
A set of points is a bit mask `m`; `decode n m` is the set. `c = false` means `D`, `true` means `E`.
The state is a pair of numbers `(eD, eE)`: bit `m` of `eD` says that `decode n m` is known not to be
in `D`; same for `eE`.

Paper proof of `refute_sound`. Invariant `Inv s`: every bit `m` set in `s.1` has `¬ D (decode n m)`,
every bit set in `s.2` has `¬ E (decode n m)`.
* `addPos`: if `D (decode n m)` and `#(decode n m) = k`, then no neighbour `m'` of `m` (one point `i`
  out, one point `j` in) is in `D`: `T = decode n m \ {i}` would have the two extensions `i`, `j`.
  And `¬ E (decode n m)` by disjointness. Same with `D`, `E` exchanged.
* `addNeg` is immediate.
* `split c m y n`: excluded middle on the membership of `decode n m`.
* `done c T`: `T` has `k - 1` points, so some `x ∉ T` gives a block; but every such extension is
  known to be excluded.
So induction on the tree gives `False`.
Mathlib/core: `Nat.testBit_or`, `Nat.testBit_xor`, `Nat.one_shiftLeft`, `Nat.testBit_two_pow`,
`List.all_eq_true`, `List.mem_range`. Generalise over the state before the induction.
-/

open Finset

namespace Erdos835

/-- The set of points whose bit is set in `m`. -/
def decode (n m : ℕ) : Finset (Fin n) := univ.filter fun x => m.testBit x = true

/-- Number of bits of `m` below `n`. -/
def pop (n m : ℕ) : ℕ := (List.range n).countP fun i => m.testBit i

/-- The numbers `m` with one bit `i` removed and one bit `j` added, as a mask of masks. -/
def nbrs (n m : ℕ) : ℕ :=
  (List.range n).foldl (fun a i => if m.testBit i then
    (List.range n).foldl (fun a j => if m.testBit j then a else
      a ||| 1 <<< ((m ^^^ 1 <<< i) ^^^ 1 <<< j)) a else a) 0

/-- Record that `m` is a block of `D` (`c = false`) or `E` (`c = true`). -/
def addPos (n : ℕ) (c : Bool) (m : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if c then (s.1 ||| 1 <<< m, s.2 ||| nbrs n m) else (s.1 ||| nbrs n m, s.2 ||| 1 <<< m)

/-- Record that `m` is not a block. -/
def addNeg (c : Bool) (m : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if c then (s.1, s.2 ||| 1 <<< m) else (s.1 ||| 1 <<< m, s.2)

inductive Cert
  | done (c : Bool) (T : ℕ)
  | split (c : Bool) (m : ℕ) (yes no : Cert)

def check (n k : ℕ) : Cert → ℕ × ℕ → Bool
  | .done c T, s => pop n T + 1 == k && (List.range n).all fun x =>
      T.testBit x || (if c then s.2 else s.1).testBit (T ||| 1 <<< x)
  | .split c m y z, s => pop n m == k && check n k y (addPos n c m s) && check n k z (addNeg c m s)

/-- Check a tree, starting from the known blocks `P` of `D` and `Q` of `E`. -/
def refute (n k : ℕ) (P Q : List ℕ) (t : Cert) : Bool :=
  P.all (pop n · == k) && Q.all (pop n · == k) &&
    check n k t (Q.foldl (fun s m => addPos n true m s)
      (P.foldl (fun s m => addPos n false m s) (0, 0)))

theorem refute_sound {n k : ℕ} {D E : Finset (Fin n) → Prop} (hD : IsDesign n k D)
    (hE : IsDesign n k E) (hDE : ∀ B, D B → ¬ E B) (P Q : List ℕ) (t : Cert)
    (hP : ∀ m ∈ P, D (decode n m)) (hQ : ∀ m ∈ Q, E (decode n m))
    (ht : refute n k P Q t = true) : False := by
  sorry

end Erdos835
