import LeanBoard.Knight.Tour

/-!
# Gluing knight's tours

Two boards stand side by side: a tour on the left one, and a closed tour on the right one. If the left tour has a step
near its upper right corner, from row 1 to row 3 in the last two columns, then the two become one tour. Take this step
out. Go over to the corner of the right board instead, walk the whole closed tour there, and come back. A closed tour
stays closed.

* `glue_lists`: the exchange of one step, for lists of squares.
* `Closed m n`: there is a closed tour with a step for gluing at the right side and one at the lower side.
* `Open m n`: the same for a tour that need not be closed.
* `Closed.glue`, `Open.glue`: two boards side by side. `Closed.swap`, `Open.swap`: exchange rows and columns.

This way of building large tours from small ones is well known. We wrote the proof ourselves, and did not follow a text.
Others had it in a prover before us. Lukas Koller joins two boards at the same squares in Isabelle
(`knights_circuit_lr_concat`, Archive of Formal Proofs, January 2022). In Lean, matheus-fsc/KnightMove has the exchange
of two steps in general (24 December 2026).
-/

open KnightTour

namespace LeanBoard.Knight

/-- The step between `x` and `y` is in the list, in one direction or the other. -/
def Has (L : List (ℕ × ℕ)) (x y : ℕ × ℕ) : Prop := [x, y] <:+: L ∨ [y, x] <:+: L

instance (L : List (ℕ × ℕ)) (x y : ℕ × ℕ) : Decidable (Has L x y) := by
  unfold Has
  infer_instance

lemma move_symm {s t : ℕ × ℕ} (h : KnightMove s t) : KnightMove t s := by
  unfold KnightMove at *
  rwa [abs_sub_comm (t.1 : ℤ), abs_sub_comm (t.2 : ℤ)]

lemma chain_reverse {L : List (ℕ × ℕ)} (h : L.IsChain KnightMove) : L.reverse.IsChain KnightMove :=
  List.isChain_reverse.2 (h.imp fun _ _ => move_symm)

lemma Has.symm {L : List (ℕ × ℕ)} {x y : ℕ × ℕ} (h : Has L x y) : Has L y x := Or.symm h

lemma Has.mono {L M : List (ℕ × ℕ)} {x y : ℕ × ℕ} (h : Has L x y) (hL : L <:+: M) : Has M x y :=
  h.imp (·.trans hL) (·.trans hL)

lemma Has.reverse {L : List (ℕ × ℕ)} {x y : ℕ × ℕ} (h : Has L x y) : Has L.reverse x y := by
  rcases h with h | h
  · exact Or.inr (by simpa using List.reverse_infix.2 h)
  · exact Or.inl (by simpa using List.reverse_infix.2 h)

lemma Has.map {L : List (ℕ × ℕ)} {x y : ℕ × ℕ} (f : ℕ × ℕ → ℕ × ℕ) (h : Has L x y) : Has (L.map f) (f x) (f y) :=
  h.imp (fun h => by simpa using h.map f) fun h => by simpa using h.map f

/-- A step of the list `l₁, x, y, l₂` is in the first part, or in the last part, or it is the step from `x` to `y`. -/
lemma infix_split {u v x y : ℕ × ℕ} {l₂ : List (ℕ × ℕ)} : ∀ {l₁ : List (ℕ × ℕ)}, [u, v] <:+: l₁ ++ x :: y :: l₂ →
    [u, v] <:+: l₁ ++ [x] ∨ (u = x ∧ v = y) ∨ [u, v] <:+: y :: l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro h
      rcases List.infix_cons_iff.1 h with h | h
      · rw [List.cons_prefix_cons, List.cons_prefix_cons] at h
        exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
      · exact Or.inr (Or.inr h)
  | cons a l ih =>
      intro h
      rw [List.cons_append] at h
      rcases List.infix_cons_iff.1 h with h | h
      · left
        rw [List.cons_prefix_cons] at h
        obtain ⟨rfl, hv⟩ := h
        refine List.IsPrefix.isInfix ?_
        rw [List.cons_append, List.cons_prefix_cons]
        refine ⟨rfl, ?_⟩
        cases l with
        | nil =>
            rw [List.nil_append, List.cons_prefix_cons] at hv
            simp [hv.1]
        | cons c l =>
            rw [List.cons_append, List.cons_prefix_cons] at hv
            simp [hv.1]
      · rcases ih h with h | h | h
        · exact Or.inl (h.trans (by rw [List.cons_append]; exact List.infix_cons (List.infix_refl _)))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

/-- The exchange, if the step goes from `x` to `y`. -/
lemma glue_forward {l₁ l₂ M : List (ℕ × ℕ)} {x y b b' : ℕ × ℕ} (hT : (l₁ ++ x :: y :: l₂).IsChain KnightMove)
    (hM : M.IsChain KnightMove) (hb : M.head? = some b) (hb' : M.getLast? = some b') (hx : KnightMove x b)
    (hy : KnightMove b' y) : (l₁ ++ x :: (M ++ y :: l₂)).IsChain KnightMove := by
  obtain ⟨h1, -, h2⟩ := List.isChain_append_cons_cons.1 hT
  rw [show l₁ ++ x :: (M ++ y :: l₂) = (l₁ ++ [x]) ++ (M ++ y :: l₂) by simp]
  refine List.isChain_append.2 ⟨h1, List.isChain_append.2 ⟨hM, h2, ?_⟩, ?_⟩
  · intro p hp q hq
    rw [hb', Option.mem_some_iff] at hp
    rw [List.head?_cons, Option.mem_some_iff] at hq
    rw [← hp, ← hq]
    exact hy
  · intro p hp q hq
    rw [List.getLast?_concat, Option.mem_some_iff] at hp
    rw [List.head?_append, hb, Option.some_or, Option.mem_some_iff] at hq
    rw [← hp, ← hq]
    exact hx

/-- **The exchange of one step.** The list `T` has the step between `x` and `y`. The list `M` goes from `b` to `b'`, and
there are knight's moves between `x` and `b` and between `y` and `b'`. Then there is one list with all squares of both.
Its ends are those of `T`. It has all steps of `M`, and all of `T` but the one. -/
theorem glue_lists {T M : List (ℕ × ℕ)} {x y b b' : ℕ × ℕ} (hT : T.IsChain KnightMove) (hxy : Has T x y)
    (hM : M.IsChain KnightMove) (hb : M.head? = some b) (hb' : M.getLast? = some b') (hx : KnightMove x b)
    (hy : KnightMove y b') : ∃ T', T'.Perm (T ++ M) ∧ T'.IsChain KnightMove ∧ T'.head? = T.head? ∧
      T'.getLast? = T.getLast? ∧ (∀ u v, Has M u v → Has T' u v) ∧
      ∀ u v, Has T u v → ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) → Has T' u v := by
  -- one direction is enough
  have main : ∀ {x y b b' : ℕ × ℕ} {M : List (ℕ × ℕ)}, [x, y] <:+: T → M.IsChain KnightMove → M.head? = some b →
      M.getLast? = some b' → KnightMove x b → KnightMove b' y → ∃ T', T'.Perm (T ++ M) ∧ T'.IsChain KnightMove ∧
      T'.head? = T.head? ∧ T'.getLast? = T.getLast? ∧ (∀ u v, Has M u v → Has T' u v) ∧
      ∀ u v, Has T u v → ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) → Has T' u v := by
    rintro x y b b' M ⟨l₁, l₂, h⟩ hM hb hb' hx hy
    have e : T = l₁ ++ x :: y :: l₂ := by rw [← h]; simp
    subst e
    have i1 : l₁ ++ [x] <:+: l₁ ++ x :: (M ++ y :: l₂) := ⟨[], M ++ y :: l₂, by simp⟩
    have i2 : y :: l₂ <:+: l₁ ++ x :: (M ++ y :: l₂) := ⟨l₁ ++ x :: M, [], by simp⟩
    have i3 : M <:+: l₁ ++ x :: (M ++ y :: l₂) := ⟨l₁ ++ [x], y :: l₂, by simp⟩
    refine ⟨l₁ ++ x :: (M ++ y :: l₂), ?_, glue_forward hT hM hb hb' hx hy, ?_, ?_, fun u v h => h.mono i3, ?_⟩
    · rw [List.append_assoc]
      refine List.Perm.append_left l₁ ?_
      rw [List.cons_append]
      exact List.Perm.cons x List.perm_append_comm
    · cases l₁ <;> simp
    · rw [show l₁ ++ x :: (M ++ y :: l₂) = (l₁ ++ x :: M) ++ y :: l₂ by simp,
        show l₁ ++ x :: y :: l₂ = (l₁ ++ [x]) ++ y :: l₂ by simp, List.getLast?_append_cons, List.getLast?_append_cons]
    · rintro u v (h | h) h1 h2
      · rcases infix_split h with h | h | h
        · exact Or.inl (h.trans i1)
        · exact absurd h h1
        · exact Or.inl (h.trans i2)
      · rcases infix_split h with h | h | h
        · exact Or.inr (h.trans i1)
        · exact absurd ⟨h.2, h.1⟩ h2
        · exact Or.inr (h.trans i2)
  rcases hxy with h | h
  · exact main h hM hb hb' hx (move_symm hy)
  · obtain ⟨T', h1, h2, h3, h4, h5, h6⟩ := main (M := M.reverse) h (chain_reverse hM)
      (by rw [List.head?_reverse, hb']) (by rw [List.getLast?_reverse, hb]) hy (move_symm hx)
    exact ⟨T', h1.trans (List.Perm.append_left T (List.reverse_perm M)), h2, h3, h4,
      fun u v h => h5 u v h.reverse, fun u v h h7 h8 => h6 u v h h8 h7⟩

/-! ## All squares exactly once -/

/-- The list has every square of the board exactly once, and nothing else. -/
def Covers (m n : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ s ∈ L, s.1 < m ∧ s.2 < n) ∧ ∀ r < m, ∀ c < n, L.count (r, c) = 1

lemma isTour_iff {m n : ℕ} {L : List (ℕ × ℕ)} : IsTour m n L ↔ Covers m n L ∧ L.IsChain KnightMove :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

lemma Covers.perm {m n : ℕ} {L M : List (ℕ × ℕ)} (h : Covers m n L) (hp : M.Perm L) : Covers m n M :=
  ⟨fun s hs => h.1 s (hp.mem_iff.1 hs), fun r hr c hc => by rw [hp.count_eq]; exact h.2 r hr c hc⟩

/-- Move a square to the right by `k` columns. -/
def shift (k : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (s.1, k + s.2)

lemma shift_injective (k : ℕ) : Function.Injective (shift k) := fun s t h => by
  simp only [shift, Prod.mk.injEq] at h
  exact Prod.ext h.1 (by omega)

lemma move_shift (k : ℕ) {s t : ℕ × ℕ} (h : KnightMove s t) : KnightMove (shift k s) (shift k t) := by
  unfold KnightMove shift at *
  push_cast
  rwa [add_sub_add_left_eq_sub]

lemma Covers.append {m p q : ℕ} {L M : List (ℕ × ℕ)} (hL : Covers m p L) (hM : Covers m q M) :
    Covers m (p + q) (L ++ M.map (shift p)) := by
  constructor
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · have := hL.1 s hs
      omega
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      have := hM.1 t ht
      simp only [shift]
      omega
  · intro r hr c hc
    rw [List.count_append]
    by_cases h : c < p
    · rw [hL.2 r hr c h, List.count_eq_zero_of_not_mem]
      intro hs
      obtain ⟨t, -, ht⟩ := List.mem_map.1 hs
      simp only [shift, Prod.mk.injEq] at ht
      omega
    · have e : (r, c) = shift p (r, c - p) := by
        simp only [shift, Prod.mk.injEq, true_and]
        omega
      rw [List.count_eq_zero_of_not_mem fun hs => h (hL.1 _ hs).2, e,
        List.count_map_of_injective _ _ (shift_injective p), hM.2 r hr (c - p) (by omega)]

lemma move_swap {s t : ℕ × ℕ} (h : KnightMove s t) : KnightMove s.swap t.swap := by
  unfold KnightMove at *
  exact h.symm.imp And.symm And.symm

lemma Covers.swap {m n : ℕ} {L : List (ℕ × ℕ)} (h : Covers m n L) : Covers n m (L.map Prod.swap) := by
  constructor
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact (h.1 t ht).symm
  · intro r hr c hc
    rw [show (r, c) = Prod.swap (c, r) from rfl, List.count_map_of_injective _ _ Prod.swap_injective]
    exact h.2 c hc r hr

/-! ## Tours that can be glued -/

/-- A closed tour that can be glued. It starts in the corner `(0, 0)`, goes on to `(1, 2)`, and its last square is
`(2, 1)`. It has the step between `(1, n - 2)` and `(3, n - 1)`, at the right side, and the one between `(m - 2, 1)` and
`(m - 1, 3)`, at the lower side. -/
def Closed (m n : ℕ) : Prop :=
  ∃ T, Covers m n ((0, 0) :: T) ∧ T.IsChain KnightMove ∧ T.head? = some (1, 2) ∧ T.getLast? = some (2, 1) ∧
    Has T (1, n - 2) (3, n - 1) ∧ Has T (m - 2, 1) (m - 1, 3)

/-- A tour with the same two steps, which need not be closed. -/
def Open (m n : ℕ) : Prop :=
  ∃ T, Covers m n T ∧ T.IsChain KnightMove ∧ Has T (1, n - 2) (3, n - 1) ∧ Has T (m - 2, 1) (m - 1, 3)

lemma chain_corner {T : List (ℕ × ℕ)} (hT : T.IsChain KnightMove) (h : T.head? = some (1, 2)) :
    ((0, 0) :: T).IsChain KnightMove := by
  match T, h with
  | c :: l, h =>
    obtain rfl : c = (1, 2) := by simpa using h
    exact List.isChain_cons_cons.2 ⟨by decide +kernel, hT⟩

lemma last_corner {T : List (ℕ × ℕ)} (h : T.getLast? = some (2, 1)) : ((0, 0) :: T).getLast? = some (2, 1) := by
  match T, h with
  | c :: l, h => rwa [List.getLast?_cons_cons]

theorem Closed.isClosedTour {m n : ℕ} (h : Closed m n) : ∃ L, IsClosedTour m n L := by
  obtain ⟨T, h1, h2, h3, h4, -, -⟩ := h
  exact ⟨_, isTour_iff.2 ⟨h1, chain_corner h2 h3⟩, (0, 0), (2, 1), rfl, last_corner h4, by decide +kernel⟩

theorem Open.isTour {m n : ℕ} (h : Open m n) : ∃ L, IsTour m n L := by
  obtain ⟨T, h1, h2, -, -⟩ := h
  exact ⟨T, isTour_iff.2 ⟨h1, h2⟩⟩

/-- Exchange rows and columns, and walk the tour the other way round. -/
theorem Closed.swap {m n : ℕ} (h : Closed m n) : Closed n m := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨(T.map Prod.swap).reverse, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h1.swap.perm (List.Perm.cons _ (List.reverse_perm _))
  · exact chain_reverse ((List.isChain_map _).2 (h2.imp fun _ _ => move_swap))
  · rw [List.head?_reverse, List.getLast?_map, h4]
    rfl
  · rw [List.getLast?_reverse, List.head?_map, h3]
    rfl
  · exact (h6.map Prod.swap).reverse
  · exact (h5.map Prod.swap).reverse

theorem Open.swap {m n : ℕ} (h : Open m n) : Open n m := by
  obtain ⟨T, h1, h2, h5, h6⟩ := h
  exact ⟨T.map Prod.swap, h1.swap, (List.isChain_map _).2 (h2.imp fun _ _ => move_swap), h6.map Prod.swap,
    h5.map Prod.swap⟩

/-- The exchange at the border between two boards with `p` and `q` columns. -/
lemma glue_border {m p q : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q) {T : List (ℕ × ℕ)} (hT : T.IsChain KnightMove)
    (hR : Has T (1, p - 2) (3, p - 1)) (hD : Has T (m - 2, 1) (m - 1, 3)) (hB : Closed m q) :
    ∃ T' M, Covers m q M ∧ T'.Perm (T ++ M.map (shift p)) ∧ T'.IsChain KnightMove ∧ T'.head? = T.head? ∧
      T'.getLast? = T.getLast? ∧ Has T' (1, p + q - 2) (3, p + q - 1) ∧ Has T' (m - 2, 1) (m - 1, 3) := by
  obtain ⟨M, h1, h2, h3, h4, h5, -⟩ := hB
  have hx : KnightMove (1, p - 2) (shift p (0, 0)) := by
    refine Or.inl ⟨by norm_num [shift], ?_⟩
    simp only [shift]
    rw [show ((p - 2 : ℕ) : ℤ) - ((p + 0 : ℕ) : ℤ) = -2 by omega]
    norm_num
  have hy : KnightMove (3, p - 1) (shift p (2, 1)) := by
    refine Or.inl ⟨by norm_num [shift], ?_⟩
    simp only [shift]
    rw [show ((p - 1 : ℕ) : ℤ) - ((p + 1 : ℕ) : ℤ) = -2 by omega]
    norm_num
  obtain ⟨T', g1, g2, g3, g4, g5, g6⟩ := glue_lists (M := ((0, 0) :: M).map (shift p)) hT hR
    ((List.isChain_map _).2 ((chain_corner h2 h3).imp fun _ _ => move_shift p)) rfl
    (by rw [List.getLast?_map, last_corner h4]; rfl) hx hy
  refine ⟨T', _, h1, g1, g2, g3, g4, ?_, ?_⟩
  · have h := g5 _ _ ((h5.mono (List.infix_cons (List.infix_refl _))).map (shift p))
    simp only [shift] at h
    rwa [show p + (q - 2) = p + q - 2 by omega, show p + (q - 1) = p + q - 1 by omega] at h
  · refine g6 _ _ hD ?_ ?_ <;> simp only [Prod.mk.injEq] <;> omega

/-- **Two closed tours side by side make one.** -/
theorem Closed.glue {m p q : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q) (hA : Closed m p) (hB : Closed m q) : Closed m (p + q) := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ := hA
  obtain ⟨T', M, g0, g1, g2, g3, g4, g5, g6⟩ := glue_border hp hq h2 h5 h6 hB
  exact ⟨T', (h1.append g0).perm (List.Perm.cons _ g1), g2, g3.trans h3, g4.trans h4, g5, g6⟩

/-- **A tour, and a closed tour to the right of it, make one tour.** -/
theorem Open.glue {m p q : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q) (hA : Open m p) (hB : Closed m q) : Open m (p + q) := by
  obtain ⟨T, h1, h2, h5, h6⟩ := hA
  obtain ⟨T', M, g0, g1, g2, -, -, g5, g6⟩ := glue_border hp hq h2 h5 h6 hB
  exact ⟨T', (h1.append g0).perm g1, g2, g5, g6⟩

end LeanBoard.Knight
