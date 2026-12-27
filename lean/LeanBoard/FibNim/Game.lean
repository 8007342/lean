import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Tactic

/-!
# Fibonacci Nim (Whinihan 1963)

Start with a pile of `n ≥ 2` coins. On the first move you may take `1` to `n - 1` coins. On every
later move you may take `1` up to twice as many coins as the previous player took. Whoever takes
the last coin wins.

Main theorems:
* `fibNimWinning_iff`: for `n ≥ 1`, the player to move wins from `(n, cap)` if and only if the
  smallest Fibonacci term `smallestPart n` in the Zeckendorf representation of `n` is `≤ cap`.
* `winning_move`: whenever `smallestPart n ≤ cap`, taking `smallestPart n` is a winning move.
* `fibonacci_nim`: for `n ≥ 2`, the first player wins if and only if `n` is **not** a Fibonacci
  number.
* `fibonacci_nim_first_move`: when `n ≥ 2` is not a Fibonacci number, taking `smallestPart n` on
  the first move forces a win.

Proof idea:
* Every positive `n` has a unique Zeckendorf representation `n = F_{j₁} + ⋯ + F_{jᵣ}` with
  `j₁ ≥ j₂ + 2 ≥ ⋯ ≥ jᵣ + 2(r - 1)` and `jᵣ ≥ 2` (`Mathlib.Data.Nat.Fib.Zeckendorf`).
* If `z = F_{jᵣ} ≤ cap`, take `z` coins. Either the pile empties, or the smallest remaining term
  is `≥ F_{jᵣ + 2} > 2 F_{jᵣ} = 2 z`, handing the opponent a losing position.
* If `cap < z`, every legal move `1 ≤ k ≤ cap` splits `z = F_{jᵣ}` into `F_{jᵣ} - k` whose smallest
  Zeckendorf term is `≤ 2 k` (proved by strong induction on `jᵣ`), handing the opponent a winning
  position.
-/

open List Nat

namespace LeanBoard.FibNim

private lemma isZeckendorfRep_iff_pairwise (l : List ℕ) :
    l.IsZeckendorfRep ↔ (l ++ [0]).Pairwise (fun a b => b + 2 ≤ a) := by
  have : Std.Antisymm (fun a b : ℕ => b + 2 ≤ a) := ⟨fun _ _ h1 h2 => by omega⟩
  have : IsTrans ℕ (fun a b => b + 2 ≤ a) := ⟨fun _ _ _ h1 h2 => by omega⟩
  exact isChain_iff_pairwise

/-- Can the player to move force a win from `n` coins when allowed to take `1..cap`? -/
def FibNimWinning (n cap : ℕ) : Prop :=
  ∃ k : ℕ, ∃ _ : 1 ≤ k, ∃ _ : k ≤ min n cap, ¬ FibNimWinning (n - k) (2 * k)
termination_by n
decreasing_by omega

lemma fibNimWinning_iff_def (n cap : ℕ) :
    FibNimWinning n cap ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ min n cap ∧ ¬ FibNimWinning (n - k) (2 * k) := by
  rw [FibNimWinning]
  constructor
  · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, h1, h2, h3⟩
  · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, h1, h2, h3⟩

lemma fibNimWinning_zero (cap : ℕ) : ¬ FibNimWinning 0 cap := by
  rw [fibNimWinning_iff_def]
  rintro ⟨k, hk1, hk2, -⟩
  omega

/-- The smallest Fibonacci summand in the Zeckendorf representation of `n` (or `0` when `n = 0`). -/
def smallestPart (n : ℕ) : ℕ :=
  match (Nat.zeckendorf n).getLast? with
  | some j => Nat.fib j
  | none => 0

lemma zeckendorf_eq_nil_iff {n : ℕ} : Nat.zeckendorf n = [] ↔ n = 0 := by
  constructor
  · intro h
    have := Nat.sum_zeckendorf_fib n
    rw [h] at this
    simpa using this.symm
  · rintro rfl
    exact Nat.zeckendorf_zero

/-- Split a nonempty list into its prefix and last element. -/
private lemma split_last {α : Type*} {l : List α} (hne : l ≠ []) :
    ∃ l₀ j, l = l₀ ++ [j] :=
  ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm⟩

/-- Unpack the last (smallest-index) entry of a nonempty Zeckendorf representation. -/
private lemma isZeckendorfRep_append_singleton {l₀ : List ℕ} {j : ℕ}
    (h : (l₀ ++ [j]).IsZeckendorfRep) :
    2 ≤ j ∧ l₀.IsZeckendorfRep ∧ ∀ a ∈ l₀, j + 2 ≤ a := by
  rw [isZeckendorfRep_iff_pairwise] at h
  rw [isZeckendorfRep_iff_pairwise]
  have h1 : Pairwise (fun a b => b + 2 ≤ a) (l₀ ++ [j, 0]) := by simpa [append_assoc] using h
  rw [pairwise_append] at h1
  refine ⟨?_, ?_, ?_⟩
  · have := pairwise_cons.1 h1.2.1
    exact this.1 0 (mem_singleton_self 0)
  · rw [pairwise_append]
    refine ⟨h1.1, pairwise_singleton .., fun a ha b hb => ?_⟩
    rw [mem_singleton] at hb
    subst hb
    exact h1.2.2 a ha 0 (by simp)
  · intro a ha
    exact h1.2.2 a ha j (by simp)

/-- Appending a nonempty Zeckendorf list with head `< j` onto a Zeckendorf list whose entries are
all `≥ j + 1` produces a valid Zeckendorf representation. -/
private lemma isZeckendorfRep_append_of_bound {l₀ r : List ℕ} {j : ℕ}
    (hl₀ : l₀.IsZeckendorfRep) (hge : ∀ a ∈ l₀, j + 1 ≤ a)
    (hr : r.IsZeckendorfRep) (hne : r ≠ []) (hlt : ∀ b ∈ r.head?, b < j) :
    (l₀ ++ r).IsZeckendorfRep := by
  rw [isZeckendorfRep_iff_pairwise] at hl₀ hr ⊢
  rw [append_assoc, pairwise_append]
  rw [pairwise_append] at hl₀
  refine ⟨hl₀.1, hr, ?_⟩
  intro a ha x hx
  rw [mem_append, mem_singleton] at hx
  rcases hx with hx | rfl
  · rcases r with _ | ⟨b, r'⟩
    · exact absurd rfl hne
    · have hb : b < j := hlt b (by simp)
      have hxb : x ≤ b := by
        rcases mem_cons.1 hx with rfl | hx'
        · exact le_rfl
        · simp only [cons_append, pairwise_cons, mem_append, mem_singleton] at hr
          have hle := hr.1 x (Or.inl hx')
          omega
      have hja := hge a ha
      omega
  · exact hl₀.2.2 a ha 0 (mem_singleton_self 0)

lemma smallestPart_of_append_singleton {l₀ : List ℕ} {j : ℕ}
    (h : (l₀ ++ [j]).IsZeckendorfRep) :
    smallestPart ((l₀ ++ [j]).map Nat.fib).sum = Nat.fib j := by
  have hz := Nat.zeckendorf_sum_fib h
  unfold smallestPart
  rw [hz, List.getLast?_concat]

lemma smallestPart_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ smallestPart n := by
  have hne : Nat.zeckendorf n ≠ [] := by
    intro h; exact absurd (zeckendorf_eq_nil_iff.1 h) (by omega)
  obtain ⟨l₀, j, hdecomp⟩ := split_last hne
  have hrep : (l₀ ++ [j]).IsZeckendorfRep := hdecomp ▸ Nat.isZeckendorfRep_zeckendorf n
  obtain ⟨hj, -, -⟩ := isZeckendorfRep_append_singleton hrep
  have hsp : smallestPart n = Nat.fib j := by
    simp [smallestPart, hdecomp]
  rw [hsp]
  exact Nat.fib_pos.2 (by omega)

lemma smallestPart_le (n : ℕ) : smallestPart n ≤ n := by
  by_cases h0 : n = 0
  · subst h0; simp [smallestPart]
  · have hne : Nat.zeckendorf n ≠ [] := by
      intro h; exact absurd (zeckendorf_eq_nil_iff.1 h) h0
    obtain ⟨l₀, j, hdecomp⟩ := split_last hne
    have hsum : ((l₀ ++ [j]).map Nat.fib).sum = n := by
      simpa [hdecomp] using Nat.sum_zeckendorf_fib n
    simp only [smallestPart, hdecomp, getLast?_concat]
    rw [← hsum]
    simp [List.map_append, List.sum_append]

/-- For `j ≥ 2`, `2 * F_j < F_{j+2}` (the gap in Zeckendorf prevents doubling across it). -/
lemma two_mul_fib_lt_fib_add_two {j : ℕ} (hj : 2 ≤ j) : 2 * Nat.fib j < Nat.fib (j + 2) := by
  have h1 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
  have h2 : Nat.fib (j + 1) = Nat.fib (j - 1) + Nat.fib j := by
    have := Nat.fib_add_two (n := j - 1)
    rwa [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at this
  have h3 : 0 < Nat.fib (j - 1) := Nat.fib_pos.2 (by omega)
  omega

/-- For `m ≥ 1`, `F_{m+1} ≤ 2 * F_m`. -/
lemma fib_add_one_le_two_mul_fib {m : ℕ} (hm : 1 ≤ m) : Nat.fib (m + 1) ≤ 2 * Nat.fib m := by
  have h1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
    have := Nat.fib_add_two (n := m - 1)
    rwa [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at this
  have h2 : Nat.fib (m - 1) ≤ Nat.fib m := Nat.fib_mono (by omega)
  omega

/-- Taking `smallestPart n` (when it is `< n`) leaves a smallest part strictly larger than
`2 * smallestPart n`. -/
lemma smallestPart_sub_gt_two_mul {n : ℕ} (hn : 1 ≤ n) (hlt : smallestPart n < n) :
    2 * smallestPart n < smallestPart (n - smallestPart n) := by
  have hne : Nat.zeckendorf n ≠ [] := by
    intro h; exact absurd (zeckendorf_eq_nil_iff.1 h) (by omega)
  obtain ⟨l₀, j, hdecomp⟩ := split_last hne
  have hrep : (l₀ ++ [j]).IsZeckendorfRep := hdecomp ▸ Nat.isZeckendorfRep_zeckendorf n
  obtain ⟨hj, hl₀, hbound⟩ := isZeckendorfRep_append_singleton hrep
  have hsp : smallestPart n = Nat.fib j := by simp [smallestPart, hdecomp]
  have hsum : (l₀.map Nat.fib).sum + Nat.fib j = n := by
    have := Nat.sum_zeckendorf_fib n
    rw [hdecomp] at this
    simpa [List.map_append, List.sum_append] using this
  have hsub : n - smallestPart n = (l₀.map Nat.fib).sum := by omega
  have hl₀_ne : l₀ ≠ [] := by
    intro h0
    rw [h0] at hsum
    simp only [map_nil, List.sum_nil, zero_add] at hsum
    omega
  obtain ⟨l₁, j', hl₀_decomp⟩ := split_last hl₀_ne
  have hz_sub : Nat.zeckendorf (n - smallestPart n) = l₀ := by
    rw [hsub]
    exact Nat.zeckendorf_sum_fib hl₀
  have hsp_sub : smallestPart (n - smallestPart n) = Nat.fib j' := by
    change (match (Nat.zeckendorf (n - smallestPart n)).getLast? with
      | some j => Nat.fib j | none => 0) = Nat.fib j'
    rw [hz_sub, hl₀_decomp, List.getLast?_concat]
  have hjj' : j + 2 ≤ j' := hbound j' (by simp [hl₀_decomp])
  rw [hsp_sub, hsp]
  exact lt_of_lt_of_le (two_mul_fib_lt_fib_add_two hj) (Nat.fib_mono hjj')

/-- For `n ≥ 1`, `smallestPart n = n` if and only if `n` is a Fibonacci number. -/
theorem smallestPart_eq_self_iff {n : ℕ} (hn : 1 ≤ n) :
    smallestPart n = n ↔ ∃ j : ℕ, n = Nat.fib j := by
  constructor
  · intro heq
    have hne : Nat.zeckendorf n ≠ [] := by
      intro h; exact absurd (zeckendorf_eq_nil_iff.1 h) (by omega)
    obtain ⟨l₀, j, hdecomp⟩ := split_last hne
    have hsp : smallestPart n = Nat.fib j := by simp [smallestPart, hdecomp]
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j < 2
    · interval_cases j
      · simp at hn
      · have hrep : ([2] : List ℕ).IsZeckendorfRep := by simp [IsZeckendorfRep]
        have hz := Nat.zeckendorf_sum_fib hrep
        simp [Nat.fib_two, Nat.fib_one] at hz ⊢
        simp [smallestPart, hz]
    · have hj2 : 2 ≤ j := by omega
      have hrep : ([j] : List ℕ).IsZeckendorfRep := by
        simpa [IsZeckendorfRep, zero_add] using hj2
      have hz : Nat.zeckendorf (Nat.fib j) = [j] := by
        simpa using Nat.zeckendorf_sum_fib hrep
      simp [smallestPart, hz]

/-- Every element of a Zeckendorf representation of `m` is `< j` when `m < F_j`. -/
private lemma head_zeckendorf_lt {m j : ℕ} (hm : 0 < m) (hlt : m < Nat.fib j) :
    ∀ b ∈ (Nat.zeckendorf m).head?, b < j := by
  rw [Nat.zeckendorf_of_pos hm]
  simp only [head?_cons, Option.mem_some_iff]
  intro b hb
  rw [← hb]
  exact Nat.greatestFib_lt.2 hlt

/-- **Key Fibonacci-splitting lemma:** for any `j ≥ 2` and `0 < k < F_j`, the smallest Zeckendorf
summand of `F_j - k` is at most `2 * k`. -/
lemma smallestPart_fib_sub_le :
    ∀ (j k : ℕ), 2 ≤ j → 0 < k → k < Nat.fib j → smallestPart (Nat.fib j - k) ≤ 2 * k
  | 0, _, hj, _, _ => by omega
  | 1, _, hj, _, _ => by omega
  | 2, k, _, hk0, hk => by simp [Nat.fib_two] at hk; omega
  | 3, k, _, hk0, hk => by
      have hk1 : k = 1 := by simp [show Nat.fib 3 = 2 by decide] at hk; omega
      subst hk1
      calc smallestPart (Nat.fib 3 - 1) ≤ Nat.fib 3 - 1 := smallestPart_le _
        _ ≤ 2 * 1 := by decide
  | m + 4, k, _, hk0, hk => by
      have hsplit : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := by
        rw [show m + 4 = (m + 2) + 2 by omega, Nat.fib_add_two]
      by_cases hkm : Nat.fib (m + 2) ≤ k
      · calc smallestPart (Nat.fib (m + 4) - k)
            ≤ Nat.fib (m + 4) - k := smallestPart_le _
          _ ≤ Nat.fib (m + 3) := by omega
          _ ≤ 2 * Nat.fib (m + 2) := fib_add_one_le_two_mul_fib (by omega)
          _ ≤ 2 * k := by omega
      · push Not at hkm
        have hpos : 0 < Nat.fib (m + 2) - k := by omega
        have hlt_fib : Nat.fib (m + 2) - k < Nat.fib (m + 2) := by omega
        let r := Nat.zeckendorf (Nat.fib (m + 2) - k)
        have hr_ne : r ≠ [] := by
          intro h; exact absurd (zeckendorf_eq_nil_iff.1 h) (by omega)
        have hrep_comb : ([m + 3] ++ r).IsZeckendorfRep :=
          isZeckendorfRep_append_of_bound (j := m + 2)
            (by simp [IsZeckendorfRep])
            (by simp)
            (Nat.isZeckendorfRep_zeckendorf _)
            hr_ne
            (head_zeckendorf_lt hpos hlt_fib)
        have hsum_comb : (([m + 3] ++ r).map Nat.fib).sum = Nat.fib (m + 4) - k := by
          rw [List.map_append, List.sum_append]
          simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero, r, Nat.sum_zeckendorf_fib]
          omega
        have hz_comb : Nat.zeckendorf (Nat.fib (m + 4) - k) = [m + 3] ++ r := by
          rw [← hsum_comb]
          exact Nat.zeckendorf_sum_fib hrep_comb
        have hsp_eq : smallestPart (Nat.fib (m + 4) - k) = smallestPart (Nat.fib (m + 2) - k) := by
          unfold smallestPart
          rw [hz_comb, List.getLast?_append_of_ne_nil _ hr_ne]
        rw [hsp_eq]
        exact smallestPart_fib_sub_le (m + 2) k (by omega) hk0 hkm
termination_by j => j

/-- Taking fewer than `smallestPart n` coins leaves a smallest Zeckendorf term at most `2 * k`. -/
lemma smallestPart_sub_le_two_mul {n k : ℕ} (hk0 : 0 < k) (hk : k < smallestPart n) :
    smallestPart (n - k) ≤ 2 * k := by
  have hn : 1 ≤ n := by have := smallestPart_le n; omega
  have hne : Nat.zeckendorf n ≠ [] := by
    intro h; exact absurd (zeckendorf_eq_nil_iff.1 h) (by omega)
  obtain ⟨l₀, j, hdecomp⟩ := split_last hne
  have hrep : (l₀ ++ [j]).IsZeckendorfRep := hdecomp ▸ Nat.isZeckendorfRep_zeckendorf n
  obtain ⟨hj, hl₀, hbound⟩ := isZeckendorfRep_append_singleton hrep
  have hsp : smallestPart n = Nat.fib j := by simp [smallestPart, hdecomp]
  rw [hsp] at hk
  have hsum : (l₀.map Nat.fib).sum + Nat.fib j = n := by
    have := Nat.sum_zeckendorf_fib n
    rw [hdecomp] at this
    simpa [List.map_append, List.sum_append] using this
  have hpos : 0 < Nat.fib j - k := by omega
  have hlt_fib : Nat.fib j - k < Nat.fib j := by omega
  let r := Nat.zeckendorf (Nat.fib j - k)
  have hr_ne : r ≠ [] := by
    intro h; exact absurd (zeckendorf_eq_nil_iff.1 h) (by omega)
  have hrep_comb : (l₀ ++ r).IsZeckendorfRep :=
    isZeckendorfRep_append_of_bound (j := j) hl₀ (fun a ha => by have := hbound a ha; omega)
      (Nat.isZeckendorfRep_zeckendorf _) hr_ne (head_zeckendorf_lt hpos hlt_fib)
  have hsum_comb : ((l₀ ++ r).map Nat.fib).sum = n - k := by
    rw [List.map_append, List.sum_append]
    simp only [r, Nat.sum_zeckendorf_fib]
    omega
  have hz_comb : Nat.zeckendorf (n - k) = l₀ ++ r := by
    rw [← hsum_comb]
    exact Nat.zeckendorf_sum_fib hrep_comb
  have hsp_eq : smallestPart (n - k) = smallestPart (Nat.fib j - k) := by
    unfold smallestPart
    rw [hz_comb, List.getLast?_append_of_ne_nil _ hr_ne]
  rw [hsp_eq]
  exact smallestPart_fib_sub_le j k hj hk0 hk

/-- **Characterization of Fibonacci Nim positions:** for `n ≥ 1`, the player to move wins from
`(n, cap)` if and only if `smallestPart n ≤ cap`. -/
theorem fibNimWinning_iff {n cap : ℕ} (hn : 1 ≤ n) :
    FibNimWinning n cap ↔ smallestPart n ≤ cap := by
  induction n using Nat.strong_induction_on generalizing cap with
  | ind n ih =>
      rw [fibNimWinning_iff_def]
      constructor
      · rintro ⟨k, hk1, hk2, hloss⟩
        by_contra hlt
        push Not at hlt
        have hk_lt_sp : k < smallestPart n := by omega
        have hk_lt_n : k < n := lt_of_lt_of_le hk_lt_sp (smallestPart_le n)
        have hpos_rem : 1 ≤ n - k := by omega
        have hwin_rem : FibNimWinning (n - k) (2 * k) :=
          (ih (n - k) (by omega) hpos_rem).2 (smallestPart_sub_le_two_mul (by omega) hk_lt_sp)
        exact hloss hwin_rem
      · intro hle
        refine ⟨smallestPart n, smallestPart_pos hn, le_min (smallestPart_le n) hle, ?_⟩
        by_cases heq : smallestPart n = n
        · rw [heq, Nat.sub_self]
          exact fibNimWinning_zero _
        · have hlt : smallestPart n < n := lt_of_le_of_ne (smallestPart_le n) heq
          have hsp_pos := smallestPart_pos hn
          have hpos_rem : 1 ≤ n - smallestPart n := by omega
          rw [ih (n - smallestPart n) (by omega) hpos_rem]
          exact not_le.2 (smallestPart_sub_gt_two_mul hn hlt)

/-- **Explicit winning move:** whenever `smallestPart n ≤ cap`, taking `smallestPart n` coins
is legal and leaves a losing position for the opponent. -/
theorem winning_move {n cap : ℕ} (hn : 1 ≤ n) (h : smallestPart n ≤ cap) :
    1 ≤ smallestPart n ∧ smallestPart n ≤ min n cap ∧
    ¬ FibNimWinning (n - smallestPart n) (2 * smallestPart n) := by
  refine ⟨smallestPart_pos hn, le_min (smallestPart_le n) h, ?_⟩
  by_cases heq : smallestPart n = n
  · rw [heq, Nat.sub_self]
    exact fibNimWinning_zero _
  · have hlt : smallestPart n < n := lt_of_le_of_ne (smallestPart_le n) heq
    rw [fibNimWinning_iff (by omega)]
    exact not_le.2 (smallestPart_sub_gt_two_mul hn hlt)

/-- **Fibonacci Nim (Whinihan 1963):** starting with `n ≥ 2` coins (first move `1..n-1`), the
first player has a winning strategy if and only if `n` is **not** a Fibonacci number. -/
theorem fibonacci_nim {n : ℕ} (hn : 2 ≤ n) :
    FibNimWinning n (n - 1) ↔ ¬ ∃ j : ℕ, n = Nat.fib j := by
  rw [fibNimWinning_iff (by omega), ← smallestPart_eq_self_iff (by omega)]
  have := smallestPart_le n
  omega

/-- **First winning move:** from any non-Fibonacci start `n ≥ 2`, taking `smallestPart n` coins
is a legal first move that forces a win. -/
theorem fibonacci_nim_first_move {n : ℕ} (hn : 2 ≤ n) (hnot : ¬ ∃ j : ℕ, n = Nat.fib j) :
    1 ≤ smallestPart n ∧ smallestPart n ≤ n - 1 ∧
    ¬ FibNimWinning (n - smallestPart n) (2 * smallestPart n) := by
  have hle : smallestPart n ≤ n - 1 := by
    have h1 := smallestPart_le n
    have h2 : smallestPart n ≠ n := fun heq => hnot ((smallestPart_eq_self_iff (by omega)).1 heq)
    omega
  have h := winning_move (by omega) hle
  exact ⟨h.1, (le_min_iff.1 h.2.1).2, h.2.2⟩

end LeanBoard.FibNim
