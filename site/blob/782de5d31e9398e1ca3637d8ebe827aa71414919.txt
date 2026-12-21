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

private lemma testBit_shl (m x : ℕ) : (1 <<< m).testBit x = true ↔ m = x := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp

private lemma mem_decode {n m : ℕ} {x : Fin n} : x ∈ decode n m ↔ m.testBit x = true := by
  simp [decode]

private lemma pop_eq_card (n m : ℕ) : pop n m = #(decode n m) := by
  have h1 : pop n m = Nat.count (fun i => m.testBit i = true) n := by
    unfold pop
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.countP_append, ih, Nat.count_succ]; simp
  rw [h1, Nat.count_eq_card_filter_range, ← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_filter, Finset.mem_range, mem_map, mem_decode, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩
  · rintro ⟨y, h, rfl⟩
    exact ⟨y.2, h⟩

private lemma foldl_bit (f : ℕ → ℕ → ℕ) (x : ℕ) (P : ℕ → Prop)
    (h : ∀ a i, (f a i).testBit x = true → a.testBit x = true ∨ P i) (l : List ℕ) :
    ∀ a, (l.foldl f a).testBit x = true → a.testBit x = true ∨ ∃ i ∈ l, P i := by
  induction l with
  | nil => intro a ha; exact Or.inl ha
  | cons b l ih =>
    intro a ha
    rcases ih _ ha with h1 | ⟨i, hi, hp⟩
    · rcases h _ _ h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨b, by simp, h2⟩
    · exact Or.inr ⟨i, by simp [hi], hp⟩

private lemma nbrs_spec {n m x : ℕ} (hx : (nbrs n m).testBit x = true) :
    ∃ i ∈ List.range n, m.testBit i = true ∧ ∃ j ∈ List.range n, m.testBit j = false ∧
      (m ^^^ 1 <<< i) ^^^ 1 <<< j = x := by
  have := foldl_bit _ x (fun i => m.testBit i = true ∧ ∃ j ∈ List.range n, m.testBit j = false ∧
      (m ^^^ 1 <<< i) ^^^ 1 <<< j = x) ?_ _ _ hx
  · simpa using this
  · intro a i h
    split at h
    · rename_i hi
      have := foldl_bit _ x (fun j => m.testBit j = false ∧
        (m ^^^ 1 <<< i) ^^^ 1 <<< j = x) ?_ _ _ h
      · exact this.imp id fun h => ⟨hi, h⟩
      · intro a j h
        split at h
        · exact Or.inl h
        · rename_i hj
          rw [Nat.testBit_or, Bool.or_eq_true, testBit_shl] at h
          exact h.imp id fun h => ⟨by simpa using hj, h⟩
    · exact Or.inl h

private lemma nbrs_not {n k : ℕ} {D : Finset (Fin n) → Prop} (hD : IsDesign n k D) {m x : ℕ}
    (hm : D (decode n m)) (hk : pop n m = k) (hx : (nbrs n m).testBit x = true) :
    ¬ D (decode n x) := by
  obtain ⟨i, hi, hmi, j, hj, hmj, rfl⟩ := nbrs_spec hx
  rw [List.mem_range] at hi hj
  intro hm'
  have hij : i ≠ j := by rintro rfl; simp [hmi] at hmj
  have hmem : (⟨i, hi⟩ : Fin n) ∈ decode n m := mem_decode.2 hmi
  have e1 : insert ⟨i, hi⟩ ((decode n m).erase ⟨i, hi⟩) = decode n m := insert_erase hmem
  have e2 : insert ⟨j, hj⟩ ((decode n m).erase ⟨i, hi⟩)
      = decode n ((m ^^^ 1 <<< i) ^^^ 1 <<< j) := by
    ext y
    have hyi : y = ⟨i, hi⟩ ↔ i = y.1 := by rw [Fin.ext_iff]; exact eq_comm
    have hyj : y = ⟨j, hj⟩ ↔ j = y.1 := by rw [Fin.ext_iff]; exact eq_comm
    rw [mem_insert, mem_erase, Ne, mem_decode, mem_decode, hyi, hyj, Nat.testBit_xor,
      Nat.testBit_xor, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Nat.testBit_two_pow]
    by_cases h1 : i = y.1
    · have h2 : j ≠ y.1 := fun h => hij (h1.trans h.symm)
      rw [h1] at hmi
      simp [h1, h2, hmi]
    · by_cases h2 : j = y.1
      · rw [h2] at hmj
        simp [h1, h2, hmj]
      · simp [h1, h2]
  have hc : #((decode n m).erase ⟨i, hi⟩) + 1 = k := by
    rw [card_erase_add_one hmem, ← pop_eq_card, hk]
  have := (hD _ hc).unique ⟨notMem_erase _ _, e1.symm ▸ hm⟩
    (y₂ := ⟨j, hj⟩) ⟨fun h => by
      have := mem_decode.1 (mem_of_mem_erase h)
      simp [hmj] at this, e2.symm ▸ hm'⟩
  exact hij (Fin.ext_iff.1 this)

/-- Every recorded exclusion is true. -/
private def Inv (n : ℕ) (D E : Finset (Fin n) → Prop) (s : ℕ × ℕ) : Prop :=
  (∀ m, s.1.testBit m = true → ¬ D (decode n m)) ∧ ∀ m, s.2.testBit m = true → ¬ E (decode n m)

private lemma or_not {n : ℕ} {D : Finset (Fin n) → Prop} {a b : ℕ}
    (ha : ∀ m, a.testBit m = true → ¬ D (decode n m))
    (hb : ∀ m, b.testBit m = true → ¬ D (decode n m)) :
    ∀ m, (a ||| b).testBit m = true → ¬ D (decode n m) := by
  intro m h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (ha m) (hb m)

private lemma shl_not {n m : ℕ} {D : Finset (Fin n) → Prop} (hm : ¬ D (decode n m)) :
    ∀ x, (1 <<< m).testBit x = true → ¬ D (decode n x) := by
  intro x h
  rwa [← (testBit_shl m x).1 h]

private lemma inv_addPos {n k : ℕ} {D E : Finset (Fin n) → Prop} (hD : IsDesign n k D)
    (hE : IsDesign n k E) (hDE : ∀ B, D B → ¬ E B) {c : Bool} {m : ℕ} {s : ℕ × ℕ}
    (hs : Inv n D E s) (hk : pop n m = k) (hm : if c then E (decode n m) else D (decode n m)) :
    Inv n D E (addPos n c m s) := by
  cases c
  · have hm : D (decode n m) := by simpa using hm
    exact ⟨or_not hs.1 fun _ => nbrs_not hD hm hk, or_not hs.2 (shl_not (hDE _ hm))⟩
  · have hm : E (decode n m) := by simpa using hm
    exact ⟨or_not hs.1 (shl_not fun h => hDE _ h hm), or_not hs.2 fun _ => nbrs_not hE hm hk⟩

private lemma done_false {n k : ℕ} {D : Finset (Fin n) → Prop} (hD : IsDesign n k D) {a T : ℕ}
    (ha : ∀ m, a.testBit m = true → ¬ D (decode n m)) (hk : pop n T + 1 = k)
    (h : ∀ x < n, T.testBit x = true ∨ a.testBit (T ||| 1 <<< x) = true) : False := by
  rw [pop_eq_card] at hk
  obtain ⟨x, ⟨hx, hd⟩, -⟩ := hD _ hk
  rcases h x x.2 with h | h
  · exact hx (mem_decode.2 h)
  · refine ha _ h ?_
    convert hd using 1
    ext y
    rw [mem_insert, mem_decode, mem_decode, Nat.testBit_or, Bool.or_eq_true, testBit_shl,
      Fin.ext_iff, or_comm, eq_comm]

private lemma check_false {n k : ℕ} {D E : Finset (Fin n) → Prop} (hD : IsDesign n k D)
    (hE : IsDesign n k E) (hDE : ∀ B, D B → ¬ E B) (t : Cert) :
    ∀ s, Inv n D E s → check n k t s = true → False := by
  induction t with
  | done c T =>
    intro s hs h
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true] at h
    cases c
    · exact done_false hD hs.1 h.1 (by simpa using h.2)
    · exact done_false hE hs.2 h.1 (by simpa using h.2)
  | split c m y z iy iz =>
    intro s hs h
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hk, hy⟩, hz⟩ := h
    by_cases hm : if c then E (decode n m) else D (decode n m)
    · exact iy _ (inv_addPos hD hE hDE hs hk hm) hy
    · refine iz _ ?_ hz
      cases c
      · exact ⟨or_not hs.1 (shl_not (by simpa using hm)), hs.2⟩
      · exact ⟨hs.1, or_not hs.2 (shl_not (by simpa using hm))⟩

private lemma inv_foldl {n k : ℕ} {D E : Finset (Fin n) → Prop} (hD : IsDesign n k D)
    (hE : IsDesign n k E) (hDE : ∀ B, D B → ¬ E B) (c : Bool) (l : List ℕ)
    (hk : ∀ m ∈ l, pop n m = k) (hl : ∀ m ∈ l, if c then E (decode n m) else D (decode n m)) :
    ∀ s, Inv n D E s → Inv n D E (l.foldl (fun s m => addPos n c m s) s) := by
  induction l with
  | nil => intro s hs; exact hs
  | cons b l ih =>
    intro s hs
    exact ih (fun m h => hk m (List.mem_cons_of_mem _ h))
      (fun m h => hl m (List.mem_cons_of_mem _ h)) _
      (inv_addPos hD hE hDE hs (hk b List.mem_cons_self) (hl b List.mem_cons_self))

theorem refute_sound {n k : ℕ} {D E : Finset (Fin n) → Prop} (hD : IsDesign n k D)
    (hE : IsDesign n k E) (hDE : ∀ B, D B → ¬ E B) (P Q : List ℕ) (t : Cert)
    (hP : ∀ m ∈ P, D (decode n m)) (hQ : ∀ m ∈ Q, E (decode n m))
    (ht : refute n k P Q t = true) : False := by
  simp only [refute, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨hp, hq⟩, hc⟩ := ht
  refine check_false hD hE hDE t _ ?_ hc
  refine inv_foldl hD hE hDE true Q hq (by simpa using hQ) _ ?_
  refine inv_foldl hD hE hDE false P hp (by simpa using hP) _ ?_
  exact ⟨fun m h => by simp at h, fun m h => by simp at h⟩

end Erdos835
