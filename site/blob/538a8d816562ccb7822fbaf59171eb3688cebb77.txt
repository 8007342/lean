import LeanBoard.Gomory.Bases

/-!
# Generalized Gomory Domino Theorem (At Most Three Missing Squares)

For every rectangular board `m × n` with `2 ≤ m` and `2 ≤ n` and any set `S` of at most three
missing squares, `board m n \ S` can be tiled by dominoes **if and only if** equally many dark
and light squares remain.

Corollaries:
* `gomory_two_missing`: Gomory's theorem (even area, 2 opposite-colour squares missing).
* `odd_one_missing`: odd × odd board with any single dark square missing.
* `odd_three_missing`: odd × odd board (`≥ 3`) with 2 dark and 1 light square missing.
-/

namespace LeanBoard.Gomory

/-- Pigeonhole: any board with `8 ≤ m` rows and at most `3` missing squares has two consecutive
hole-free rows (among the four disjoint pairs `(0,1), (2,3), (4,5), (6,7)`). -/
lemma exists_empty_pair_of_ge_eight {m : ℕ} (hm : 8 ≤ m) {S : Finset Square} (h3 : S.card ≤ 3) :
    ∃ k, k + 1 < m ∧ ∀ p ∈ S, p.1 ≠ k ∧ p.1 ≠ k + 1 := by
  by_contra hall
  push Not at hall
  obtain ⟨p0, hp0, h0⟩ := hall 0 (by omega)
  obtain ⟨p1, hp1, h1⟩ := hall 2 (by omega)
  obtain ⟨p2, hp2, h2⟩ := hall 4 (by omega)
  obtain ⟨p3, hp3, h3'⟩ := hall 6 (by omega)
  have hsub : ({p0, p1, p2, p3} : Finset Square) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({p0, p1, p2, p3} : Finset Square).card = 4 := by
    have d01 : p0 ≠ p1 := fun e => by rw [e] at h0; omega
    have d02 : p0 ≠ p2 := fun e => by rw [e] at h0; omega
    have d03 : p0 ≠ p3 := fun e => by rw [e] at h0; omega
    have d12 : p1 ≠ p2 := fun e => by rw [e] at h1; omega
    have d13 : p1 ≠ p3 := fun e => by rw [e] at h1; omega
    have d23 : p2 ≠ p3 := fun e => by rw [e] at h2; omega
    simp [Finset.card_insert_of_notMem, d01, d02, d03, d12, d13, d23]
  have := Finset.card_le_card hsub
  omega

/-- Pull a set `S` down by 2 rows above a hole-free pair `{k, k + 1}`. -/
def dropRow (k : ℕ) (p : Square) : Square :=
  (if p.1 < k then p.1 else p.1 - 2, p.2)

lemma liftRow_dropRow {k : ℕ} {p : Square} (hp : p.1 ≠ k ∧ p.1 ≠ k + 1) :
    liftRow k (dropRow k p) = p := by
  by_cases h : p.1 < k
  · simp [liftRow, dropRow, h]
  · simp [liftRow, dropRow, h, show ¬ p.1 - 2 < k by omega]
    exact Prod.ext (by omega) rfl

lemma image_liftRow_dropRow {k : ℕ} {S : Finset Square}
    (hempty : ∀ p ∈ S, p.1 ≠ k ∧ p.1 ≠ k + 1) :
    (S.image (dropRow k)).image (liftRow k) = S := by
  rw [Finset.image_image]
  ext p
  simp only [Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [liftRow_dropRow (hempty q hq)]
  · intro hp
    exact ⟨p, hp, liftRow_dropRow (hempty p hp)⟩

lemma card_dropRow_le {k : ℕ} (S : Finset Square) :
    (S.image (dropRow k)).card ≤ S.card :=
  Finset.card_image_le

lemma dropRow_sub_board {m n k : ℕ} (hk : k ≤ m) {S : Finset Square} (hS : S ⊆ board (m + 2) n)
    (hempty : ∀ p ∈ S, p.1 ≠ k ∧ p.1 ≠ k + 1) :
    S.image (dropRow k) ⊆ board m n := by
  intro q hq
  rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
  have hpb := mem_board.1 (hS hp)
  have hpe := hempty p hp
  exact mem_board.2 ⟨by dsimp [dropRow]; split_ifs <;> omega, hpb.2⟩

/-- Pull a set `S` left by 2 columns past a hole-free pair `{k, k + 1}`. -/
def dropCol (k : ℕ) (p : Square) : Square :=
  (p.1, if p.2 < k then p.2 else p.2 - 2)

lemma liftCol_dropCol {k : ℕ} {p : Square} (hp : p.2 ≠ k ∧ p.2 ≠ k + 1) :
    liftCol k (dropCol k p) = p := by
  by_cases h : p.2 < k
  · simp [liftCol, dropCol, h]
  · simp [liftCol, dropCol, h, show ¬ p.2 - 2 < k by omega]
    exact Prod.ext rfl (by omega)

lemma image_liftCol_dropCol {k : ℕ} {S : Finset Square}
    (hempty : ∀ p ∈ S, p.2 ≠ k ∧ p.2 ≠ k + 1) :
    (S.image (dropCol k)).image (liftCol k) = S := by
  rw [Finset.image_image]
  ext p
  simp only [Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [liftCol_dropCol (hempty q hq)]
  · intro hp
    exact ⟨p, hp, liftCol_dropCol (hempty p hp)⟩

lemma dropCol_sub_board {m n k : ℕ} (hk : k ≤ n) {S : Finset Square} (hS : S ⊆ board m (n + 2))
    (hempty : ∀ p ∈ S, p.2 ≠ k ∧ p.2 ≠ k + 1) :
    S.image (dropCol k) ⊆ board m n := by
  intro q hq
  rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
  have hpb := mem_board.1 (hS hp)
  have hpe := hempty p hp
  exact mem_board.2 ⟨hpb.1, by dsimp [dropCol]; split_ifs <;> omega⟩

/-- Core strong induction on `m + n`. -/
private theorem domino_at_most_three_aux :
    ∀ s m n : ℕ, m + n = s → 2 ≤ m → 2 ≤ n →
      ∀ {S : Finset Square}, S ⊆ board m n → S.card ≤ 3 → Balanced (board m n \ S) →
      DominoTileable (board m n \ S) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro m n hs hm hn S hS h3 hbal
    by_cases hredR : 4 ≤ m ∧ ∃ k, k + 1 < m ∧ ∀ p ∈ S, p.1 ≠ k ∧ p.1 ≠ k + 1
    · rcases hredR with ⟨hm4, k, hk, hempty⟩
      have hk' : k ≤ m - 2 := by omega
      have hS' : S.image (dropRow k) ⊆ board (m - 2) n :=
        dropRow_sub_board hk' (by rwa [show m - 2 + 2 = m by omega]) hempty
      have hlift : (S.image (dropRow k)).image (liftRow k) = S := image_liftRow_dropRow hempty
      have hbal' : Balanced (board (m - 2) n \ S.image (dropRow k)) := by
        have := (balanced_insert_two_rows hk' hS').1
        rw [hlift, show m - 2 + 2 = m by omega] at this
        exact this hbal
      have htile' := ih ((m - 2) + n) (by omega) (m - 2) n rfl (by omega) hn hS'
        (le_trans (card_dropRow_le S) h3) hbal'
      have hins := insert_two_rows hk' hS' htile'
      rwa [hlift, show m - 2 + 2 = m by omega] at hins
    · by_cases hredC : 4 ≤ n ∧ ∃ k, k + 1 < n ∧ ∀ p ∈ S, p.2 ≠ k ∧ p.2 ≠ k + 1
      · rcases hredC with ⟨hn4, k, hk, hempty⟩
        have hk' : k ≤ n - 2 := by omega
        have hS' : S.image (dropCol k) ⊆ board m (n - 2) :=
          dropCol_sub_board hk' (by rwa [show n - 2 + 2 = n by omega]) hempty
        have hlift : (S.image (dropCol k)).image (liftCol k) = S := image_liftCol_dropCol hempty
        have hbal' : Balanced (board m (n - 2) \ S.image (dropCol k)) := by
          have := (balanced_insert_two_cols hk' hS').1
          rw [hlift, show n - 2 + 2 = n by omega] at this
          exact this hbal
        have htile' := ih (m + (n - 2)) (by omega) m (n - 2) rfl hm (by omega) hS'
          (le_trans Finset.card_image_le h3) hbal'
        have hins := insert_two_cols hk' hS' htile'
        rwa [hlift, show n - 2 + 2 = n by omega] at hins
      · -- Irreducible: both sides are ≤ 7 by pigeonhole!
        have hm7 : m ≤ 7 := by
          by_contra h8
          obtain ⟨k, hk, he⟩ := exists_empty_pair_of_ge_eight (m := m) (by omega) h3
          exact hredR ⟨by omega, k, hk, he⟩
        have hn7 : n ≤ 7 := by
          by_contra h8
          have hSswap : S.image Prod.swap ⊆ board n m := by
            intro q hq
            rcases Finset.mem_image.1 hq with ⟨⟨r, c⟩, hmem, rfl⟩
            exact mem_board.2 ⟨(mem_board.1 (hS hmem)).2, (mem_board.1 (hS hmem)).1⟩
          obtain ⟨k, hk, he⟩ := exists_empty_pair_of_ge_eight (m := n) (S := S.image Prod.swap)
            (by omega) (le_trans Finset.card_image_le h3)
          exact hredC ⟨by omega, k, hk, fun p hp => by
            have := he p.swap (Finset.mem_image_of_mem _ hp)
            simpa [Prod.swap] using this⟩
        have hirrR : 4 ≤ m → ∀ k, k + 1 < m → ∃ p ∈ S, p.1 = k ∨ p.1 = k + 1 := fun hm4 k hk => by
          by_contra hno
          push Not at hno
          exact hredR ⟨hm4, k, hk, hno⟩
        have hirrC : 4 ≤ n → ∀ k, k + 1 < n → ∃ p ∈ S, p.2 = k ∨ p.2 = k + 1 := fun hn4 k hk => by
          by_contra hno
          push Not at hno
          exact hredC ⟨hn4, k, hk, hno⟩
        by_cases hmn : m ≤ n
        · exact base_irreducible hm hmn hn7 hS h3 hbal hirrR hirrC
        · refine dominoTileable_swap ?_
          have hSswap : S.image Prod.swap ⊆ board n m := by
            intro q hq
            rcases Finset.mem_image.1 hq with ⟨⟨r, c⟩, hmem, rfl⟩
            exact mem_board.2 ⟨(mem_board.1 (hS hmem)).2, (mem_board.1 (hS hmem)).1⟩
          exact base_irreducible hn (by omega) hm7 hSswap (le_trans Finset.card_image_le h3)
            (balanced_swap hbal)
            (fun hn4 k hk => by
              obtain ⟨p, hp, hpc⟩ := hirrC hn4 k hk
              exact ⟨p.swap, Finset.mem_image_of_mem _ hp, hpc⟩)
            (fun hm4 k hk => by
              obtain ⟨p, hp, hpr⟩ := hirrR hm4 k hk
              exact ⟨p.swap, Finset.mem_image_of_mem _ hp, hpr⟩)

/-- **Generalized Gomory Domino Theorem (at most 3 missing squares).** For `2 ≤ m` and `2 ≤ n`,
and any `S ⊆ board m n` with `S.card ≤ 3`, `board m n \ S` is domino-tileable if and only if
equally many dark and light squares remain. -/
theorem domino_at_most_three {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {S : Finset Square} (hS : S ⊆ board m n) (h3 : S.card ≤ 3) :
    DominoTileable (board m n \ S) ↔ Balanced (board m n \ S) := by
  refine ⟨balanced_of_dominoTileable, ?_⟩
  exact domino_at_most_three_aux (m + n) m n rfl hm hn hS h3

private lemma balanced_board_sdiff {m n : ℕ} {S : Finset Square} (hS : S ⊆ board m n) :
    Balanced (board m n \ S) ↔
      (m * n + 1) / 2 - (S.filter fun p => Even (p.1 + p.2)).card =
      (m * n) / 2 - (S.filter fun p => ¬ Even (p.1 + p.2)).card := by
  have hfs : ∀ (P : Square → Prop) [DecidablePred P],
      ((board m n \ S).filter P).card = ((board m n).filter P).card - (S.filter P).card :=
    fun P _ => by
      rw [show (board m n \ S).filter P = (board m n).filter P \ S.filter P by
            ext p; simp; tauto,
        Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.filter_subset_filter _ hS)]
  unfold Balanced
  rw [hfs, hfs, (board_parity_counts m n).1, (board_parity_counts m n).2]

/-- Corollary (Gomory's theorem): on any even-area board with `2 ≤ m, n`, removing any two
squares of opposite colour leaves a domino-tileable board. -/
theorem gomory_two_missing {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (heven : Even (m * n))
    {p q : Square} (hp : p ∈ board m n) (hq : q ∈ board m n) (hne : p ≠ q)
    (hcol : (p.1 + p.2) % 2 ≠ (q.1 + q.2) % 2) :
    DominoTileable (board m n \ {p, q}) := by
  have hS : ({p, q} : Finset Square) ⊆ board m n :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)
  have hcard : ({p, q} : Finset Square).card ≤ 3 := by
    rw [Finset.card_pair hne]; omega
  rw [domino_at_most_three hm hn hS hcard, balanced_board_sdiff hS]
  have hhalf : (m * n + 1) / 2 = (m * n) / 2 := by
    rcases heven with ⟨t, ht⟩; omega
  rw [hhalf]
  congr 1
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton, Finset.filter_singleton]
  have hnp : ¬ (p ∈ ({q} : Finset Square)) := by simpa using hne
  by_cases ep : Even (p.1 + p.2)
  · have hnq : ¬ Even (q.1 + q.2) := by rw [Nat.even_iff] at ep ⊢; omega
    rw [ite_eq_left ep, ite_eq_right hnq, ite_eq_right (not_not.2 ep), ite_eq_left hnq,
      Finset.card_insert_of_notMem (by simp), Finset.card_empty, Finset.card_singleton]
  · have hqev : Even (q.1 + q.2) := by rw [Nat.even_iff] at ep ⊢; omega
    rw [ite_eq_right ep, ite_eq_left hqev, ite_eq_left ep, ite_eq_right (not_not.2 hqev),
      Finset.card_singleton, Finset.card_insert_of_notMem (by simp), Finset.card_empty]

/-- Corollary: on an odd × odd board (`3 ≤ m, n`), removing any single dark square leaves a
domino-tileable board. -/
theorem odd_one_missing {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hmo : Odd m) (hno : Odd n)
    {p : Square} (hp : p ∈ board m n) (hdark : Even (p.1 + p.2)) :
    DominoTileable (board m n \ {p}) := by
  have hS : ({p} : Finset Square) ⊆ board m n := Finset.singleton_subset_iff.2 hp
  rw [domino_at_most_three (by omega) (by omega) hS (by simp), balanced_board_sdiff hS]
  have hodd : m * n % 2 = 1 := by
    rcases hmo with ⟨a, rfl⟩; rcases hno with ⟨b, rfl⟩
    have : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
    omega
  have h9 : 9 ≤ m * n := by nlinarith
  rw [Finset.filter_singleton, Finset.filter_singleton,
    ite_eq_left hdark, ite_eq_right (not_not.2 hdark), Finset.card_singleton, Finset.card_empty]
  omega

/-- Corollary: on an odd × odd board (`3 ≤ m, n`), removing any two dark squares and one light
square leaves a domino-tileable board. -/
theorem odd_three_missing {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hmo : Odd m) (hno : Odd n)
    {p q r : Square} (hp : p ∈ board m n) (hq : q ∈ board m n) (hr : r ∈ board m n)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hdp : Even (p.1 + p.2)) (hdq : Even (q.1 + q.2)) (hlr : ¬ Even (r.1 + r.2)) :
    DominoTileable (board m n \ {p, q, r}) := by
  have hS : ({p, q, r} : Finset Square) ⊆ board m n :=
    Finset.insert_subset hp (Finset.insert_subset hq (Finset.singleton_subset_iff.2 hr))
  have hcard : ({p, q, r} : Finset Square).card ≤ 3 := by
    simp [Finset.card_insert_of_notMem, hpq, hpr, hqr]
  rw [domino_at_most_three (by omega) (by omega) hS hcard, balanced_board_sdiff hS]
  have hodd : m * n % 2 = 1 := by
    rcases hmo with ⟨a, rfl⟩; rcases hno with ⟨b, rfl⟩
    have : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
    omega
  have h9 : 9 ≤ m * n := by nlinarith
  have hd_card : (({p, q, r} : Finset Square).filter fun s => Even (s.1 + s.2)).card = 2 := by
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton,
      ite_eq_left hdp, ite_eq_left hdq, ite_eq_right hlr,
      Finset.card_insert_of_notMem (by simp [hpq]),
      Finset.card_insert_of_notMem (by simp), Finset.card_empty]
  have hl_card : (({p, q, r} : Finset Square).filter fun s => ¬ Even (s.1 + s.2)).card = 1 := by
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton,
      ite_eq_right (not_not.2 hdp), ite_eq_right (not_not.2 hdq), ite_eq_left hlr, Finset.card_singleton]
  rw [hd_card, hl_card]
  omega

end LeanBoard.Gomory
