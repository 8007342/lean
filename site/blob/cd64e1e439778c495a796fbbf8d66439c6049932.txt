import LeanBoard.Defs.FibonacciNim
import LeanBoard.FibNim.Game

/-!
# Fibonacci Nim: from the trusted definition to the proof

* `canWin_iff`: the trusted `CanWin` says the same as `FibNimWinning` in `Game.lean`.
* `canWin_iff_strategy`: "can force a win" in the sense of the definition means that there is a strategy. A strategy
  says for every position how many coins to take. It wins if in every game that is played to the end, whatever the
  other player does, the player who follows it takes the last coin.
* `exists_split`, `split_unique`: every number can be split into Fibonacci numbers that are no neighbours, in one way
  only. This is Zeckendorf's theorem, from Mathlib.
* `start_iff`, `smallest_part_wins`: the two halves of the trusted statement.
-/

open FibonacciNim

namespace LeanBoard.FibNim

lemma canWin_def (n limit : ℕ) :
    CanWin n limit ↔ ∃ k, (1 ≤ k ∧ k ≤ limit ∧ k ≤ n) ∧ ¬ CanWin (n - k) (2 * k) := by
  rw [CanWin]
  exact ⟨fun ⟨k, h, hk⟩ => ⟨k, h, hk⟩, fun ⟨k, h, hk⟩ => ⟨k, h, hk⟩⟩

theorem canWin_iff {n limit : ℕ} : CanWin n limit ↔ FibNimWinning n limit := by
  induction n using Nat.strong_induction_on generalizing limit with
  | _ n ih =>
    rw [canWin_def, fibNimWinning_iff_def]
    refine exists_congr fun k => ⟨fun ⟨h, hk⟩ => ⟨h.1, le_min h.2.2 h.2.1, ?_⟩, fun ⟨h1, h2, hk⟩ => ⟨⟨h1, ?_⟩, ?_⟩⟩
    · rwa [← ih (n - k) (by omega)]
    · omega
    · rwa [ih (n - k) (by omega)]

/-! ## Strategies, and games played to the end -/

/-- The list of numbers is a game played to the end: `n` coins, at most `limit` in the first move, every move allowed by
the rules, and no coin left at the end. -/
def Game : ℕ → ℕ → List ℕ → Prop
  | n, _, [] => n = 0
  | n, limit, k :: ks => (1 ≤ k ∧ k ≤ limit ∧ k ≤ n) ∧ Game (n - k) (2 * k) ks

/-- The player who moves first in this game, and then every other time, always takes what the strategy `σ` says. -/
def Follows (σ : ℕ → ℕ → ℕ) : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | n, limit, [k] => k = σ n limit
  | n, limit, k :: j :: ks => k = σ n limit ∧ Follows σ (n - k - j) (2 * j) ks

/-- The strategy never breaks the rules. -/
def Allowed (σ : ℕ → ℕ → ℕ) : Prop := ∀ n limit, 1 ≤ n → 1 ≤ limit → 1 ≤ σ n limit ∧ σ n limit ≤ limit ∧ σ n limit ≤ n

/-- Against every strategy there is a lost game, if the position is not a winning one. -/
lemma exists_lost_game {σ : ℕ → ℕ → ℕ} (hσ : Allowed σ) (n : ℕ) : ∀ limit, 1 ≤ limit → ¬ CanWin n limit →
    ∃ ks, Game n limit ks ∧ Follows σ n limit ks ∧ Even ks.length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro limit hl h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨[], rfl, trivial, by simp⟩
    · have hk := hσ n limit hn hl
      have h1 : CanWin (n - σ n limit) (2 * σ n limit) := by
        by_contra h1
        exact h ((canWin_def _ _).2 ⟨_, hk, h1⟩)
      obtain ⟨j, hj, h2⟩ := (canWin_def _ _).1 h1
      obtain ⟨ks, h3, h4, h5⟩ := ih _ (by omega) (2 * j) (by omega) h2
      refine ⟨σ n limit :: j :: ks, ⟨hk, hj, h3⟩, ⟨rfl, h4⟩, ?_⟩
      simpa [Nat.even_add_one] using h5

/-- **"Can force a win" means: there is a winning strategy.** The player who begins takes the last coin exactly if the
number of moves is odd. -/
theorem canWin_iff_strategy {n limit : ℕ} (hl : 1 ≤ limit) : CanWin n limit ↔
    ∃ σ, Allowed σ ∧ ∀ ks, Game n limit ks → Follows σ n limit ks → Odd ks.length := by
  classical
  constructor
  · intro h
    -- take a winning move if there is one, and one coin if not
    let σ : ℕ → ℕ → ℕ := fun n limit => if h : CanWin n limit then ((canWin_def n limit).1 h).choose else 1
    have hσ : ∀ {n limit}, CanWin n limit → (1 ≤ σ n limit ∧ σ n limit ≤ limit ∧ σ n limit ≤ n) ∧
        ¬ CanWin (n - σ n limit) (2 * σ n limit) := fun {n limit} h => by
      simp only [σ, dite_eq_left h]
      exact ((canWin_def n limit).1 h).choose_spec
    refine ⟨σ, fun n limit h1 h2 => ?_, ?_⟩
    · by_cases h : CanWin n limit
      · exact (hσ h).1
      · simp only [σ, dite_eq_right h]
        omega
    · clear hl
      induction n using Nat.strong_induction_on generalizing limit with
      | _ n ih =>
        have h1 := hσ h
        intro ks hg hf
        match ks, hg, hf with
        | [], hg, _ =>
            have hg' : n = 0 := hg
            omega
        | [k], _, _ => simp
        | k :: j :: ks, hg, hf =>
            obtain ⟨hk, hj, hg⟩ := hg
            obtain ⟨rfl, hf⟩ := hf
            have h2 : CanWin (n - σ n limit - j) (2 * j) := by
              by_contra h2
              exact h1.2 ((canWin_def _ _).2 ⟨j, hj, h2⟩)
            have h3 := ih _ (by omega) h2 ks hg hf
            simpa [Nat.odd_add_one] using h3
  · rintro ⟨σ, hσ, h⟩
    by_contra hn
    obtain ⟨ks, h1, h2, h3⟩ := exists_lost_game hσ n limit hl hn
    exact (Nat.not_even_iff_odd.2 (h ks h1 h2)) h3

/-! ## The split into Fibonacci numbers -/

lemma zeckendorf_pairwise (n : ℕ) : (Nat.zeckendorf n ++ [0]).Pairwise fun a b => b + 2 ≤ a := by
  have : IsTrans ℕ (fun a b => b + 2 ≤ a) := ⟨fun _ _ _ h1 h2 => by omega⟩
  exact List.isChain_iff_pairwise.1 (Nat.isZeckendorfRep_zeckendorf n)

/-- The set of the numbers in Mathlib's list is a split. -/
lemma isSplit_zeckendorf (n : ℕ) : IsSplit (Nat.zeckendorf n).toFinset n := by
  have h := List.pairwise_append.1 (zeckendorf_pairwise n)
  have hd : (Nat.zeckendorf n).Nodup := h.1.imp fun h => by omega
  refine ⟨fun j hj => ⟨?_, fun hj' => ?_⟩, ?_⟩
  · simpa using h.2.2 j (List.mem_toFinset.1 hj) 0 (by simp)
  · have : Std.Symm fun a b : ℕ => b + 2 ≤ a ∨ a + 2 ≤ b := ⟨fun _ _ h => h.symm⟩
    have := (h.1.imp (S := fun a b : ℕ => b + 2 ≤ a ∨ a + 2 ≤ b) fun h => Or.inl h).forall
      (List.mem_toFinset.1 hj) (List.mem_toFinset.1 hj') (by omega)
    omega
  · rw [List.sum_toFinset _ hd, Nat.sum_zeckendorf_fib]

theorem exists_split (n : ℕ) : ∃ J, IsSplit J n := ⟨_, isSplit_zeckendorf n⟩

/-- There is only one split. -/
theorem split_unique {J : Finset ℕ} {n : ℕ} (h : IsSplit J n) : J = (Nat.zeckendorf n).toFinset := by
  obtain ⟨hJ, hsum⟩ := h
  set l := J.sort (· ≥ ·) with hl
  have hmem : ∀ j, j ∈ l ↔ j ∈ J := fun j => Finset.mem_sort _
  have hd : l.Nodup := Finset.sort_nodup _ _
  have h1 : l.Pairwise fun a b => b + 2 ≤ a := by
    refine ((Finset.pairwise_sort J (· ≥ ·)).and hd).imp_of_mem fun {a b} ha hb hab => ?_
    have h2 := (hJ b ((hmem b).1 hb)).2
    have h3 : a ≠ b + 1 := fun e => h2 (e ▸ (hmem a).1 ha)
    have h4 : b ≤ a := hab.1
    have h5 := hab.2
    omega
  have hz : l.IsZeckendorfRep := by
    have : IsTrans ℕ (fun a b => b + 2 ≤ a) := ⟨fun _ _ _ h1 h2 => by omega⟩
    refine List.isChain_iff_pairwise.2 (List.pairwise_append.2 ⟨h1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩)
    rw [List.mem_singleton] at hb
    have := (hJ a ((hmem a).1 ha)).1
    omega
  have hs : (l.map Nat.fib).sum = n := by
    rw [← List.sum_toFinset _ hd, hl, Finset.sort_toFinset, hsum]
  rw [← hs, Nat.zeckendorf_sum_fib hz, hl, Finset.sort_toFinset]

/-- Antigravity's `smallestPart n` is the Fibonacci number with the smallest number in the split. -/
lemma smallestPart_eq {J : Finset ℕ} {n m : ℕ} (h : IsSplit J n) (hm : m ∈ J) (hmin : ∀ j ∈ J, m ≤ j) :
    smallestPart n = Nat.fib m := by
  rw [split_unique h] at hm hmin
  have hp := zeckendorf_pairwise n
  unfold smallestPart
  rcases List.eq_nil_or_concat (Nat.zeckendorf n) with h0 | ⟨l, j, hl⟩
  · simp [h0] at hm
  · rw [List.concat_eq_append] at hl
    rw [hl] at hm hmin hp ⊢
    rw [List.getLast?_concat]
    have h1 := hmin j (by simp)
    have h2 := (List.pairwise_append.1 (List.pairwise_append.1 hp).1).2.2
    have h3 : j = m := by
      rcases List.mem_append.1 (List.mem_toFinset.1 hm) with h | h
      · have := h2 m h j (by simp)
        omega
      · exact (List.mem_singleton.1 h).symm
    rw [h3]

/-! ## The two halves of the statement -/

/-- **Who wins**: the first player has a winning first move exactly if `n` is no Fibonacci number. -/
theorem start_iff {n : ℕ} (hn : 2 ≤ n) : (∃ k, WinningStart n k) ↔ ¬ ∃ j, n = Nat.fib j := by
  rw [← fibonacci_nim hn, fibNimWinning_iff_def]
  refine exists_congr fun k => ?_
  rw [WinningStart, canWin_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, h3⟩

/-- **How**: the smallest part of any split is a winning first move, if `n` is no Fibonacci number. -/
theorem smallest_part_wins {n m : ℕ} (hn : 2 ≤ n) (hf : ¬ ∃ j, n = Nat.fib j) {J : Finset ℕ} (hJ : IsSplit J n)
    (hm : m ∈ J) (hmin : ∀ j ∈ J, m ≤ j) : WinningStart n (Nat.fib m) := by
  have h := fibonacci_nim_first_move hn hf
  rw [smallestPart_eq hJ hm hmin] at h
  exact ⟨h.1, by omega, fun hw => h.2.2 (canWin_iff.1 hw)⟩

/-- There is a split, and its smallest part is a winning first move. -/
theorem exists_smallest_part_wins {n : ℕ} (hn : 2 ≤ n) (hf : ¬ ∃ j, n = Nat.fib j) :
    ∃ J, IsSplit J n ∧ ∃ m ∈ J, (∀ j ∈ J, m ≤ j) ∧ WinningStart n (Nat.fib m) := by
  obtain ⟨J, hJ⟩ := exists_split n
  have hne : J.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have h := hJ.2
    simp at h
    omega
  have hmin : ∀ j ∈ J, J.min' hne ≤ j := fun j hj => J.min'_le j hj
  exact ⟨J, hJ, _, J.min'_mem hne, hmin, smallest_part_wins hn hf hJ (J.min'_mem hne) hmin⟩

end LeanBoard.FibNim
