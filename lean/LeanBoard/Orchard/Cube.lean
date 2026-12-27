import LeanBoard.Orchard.Hidden

/-!
# Hidden cubes in every number of directions, and how far out they are

An orchard in the plane has two directions, one in space has three. Here a tree is a list `x` of `d` whole numbers
above 0. It is hidden if another tree `a` is on the same ray and nearer.

* `exists_hidden_cube`: for all `d` and `k` there is a hidden cube with `k` trees along each side, and its first
  corner is not farther out than the product of the first `k ^ d` primes, in every direction.
* `hidden_square_with_bound`: for the plane. For `k = 2` the bound is `2 · 3 · 5 · 7 = 210`; the nearest square is at
  `(14, 20)`. So the bound is far from the best.
* `hidden_square_far_out`: beyond every distance there are more of them.
* `hidden_rectangle`: rectangles too.

The proof gives every tree of the cube its own prime. The Chinese remainder theorem chooses each coordinate of the
corner, such that the prime of a tree divides all its coordinates. Then dividing them by this prime gives the nearer
tree.
-/

open Finset

namespace LeanBoard.Orchard

variable {d : ℕ}

/-- The tree `x` is hidden: some tree `a` is on the same ray from the origin and nearer. -/
def Hidden (x : Fin d → ℕ) : Prop :=
  ∃ a : Fin d → ℕ, (∀ c, 0 < a c ∧ a c < x c) ∧ ∀ c c', a c * x c' = a c' * x c

/-- In the plane this is `BlockedFromOrigin`. -/
theorem hidden_iff_blocked (x y : ℕ) : Hidden ![x, y] ↔ BlockedFromOrigin x y := by
  constructor
  · rintro ⟨a, h, e⟩
    exact ⟨a 0, a 1, (h 0).1, (h 0).2, (h 1).1, (h 1).2, e 0 1⟩
  · rintro ⟨a, b, ha, hax, hb, hby, e⟩
    refine ⟨![a, b], fun c => by fin_cases c <;> simp [*], fun c c' => ?_⟩
    fin_cases c <;> fin_cases c' <;> simp [e]

lemma hidden_of_prime {x : Fin d → ℕ} (hx : ∀ c, 0 < x c) {p : ℕ} (hp : p.Prime) (h : ∀ c, p ∣ x c) : Hidden x := by
  choose a ha using h
  have ha0 : ∀ c, 0 < a c := fun c => Nat.pos_of_ne_zero fun h0 => (hx c).ne' (by rw [ha, h0, mul_zero])
  refine ⟨a, fun c => ⟨ha0 c, ?_⟩, fun c c' => ?_⟩
  · rw [ha c]
    exact lt_mul_of_one_lt_left (ha0 c) hp.one_lt
  · rw [ha c, ha c']
    ring

/-- One coordinate: the Chinese remainder theorem, with a bound. -/
private lemma exists_start {k : ℕ} (m : Fin k → ℕ) (h0 : ∀ j, 0 < m j) (hc : ∀ i j, i ≠ j → (m i).Coprime (m j)) :
    ∃ x, 0 < x ∧ x ≤ ∏ j, m j ∧ ∀ j : Fin k, m j ∣ x + j := by
  have hs : ∀ j ∈ (univ : Finset (Fin k)), m j ≠ 0 := fun j _ => (h0 j).ne'
  have pp : Set.Pairwise ((univ : Finset (Fin k)) : Set (Fin k)) (Function.onFun Nat.Coprime m) :=
    fun i _ j _ hij => hc i j hij
  let z := Nat.chineseRemainderOfFinset (fun j => (m j - 1) * (j + 1)) m univ hs pp
  refine ⟨z + 1, Nat.succ_pos _, Nat.chineseRemainderOfFinset_lt_prod _ m hs pp, fun j => ?_⟩
  have h1 : (z : ℕ) + (j + 1) ≡ (m j - 1) * (j + 1) + (j + 1) [MOD m j] := (z.2 j (mem_univ j)).add_right _
  have h2 : (m j - 1) * (j + 1) + (j + 1) = m j * (j + 1) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (h0 j).ne'
    rw [hr]
    simp
    ring
  rw [h2] at h1
  have h3 := (Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _))))
  rwa [show (z : ℕ) + 1 + j = z + (j + 1) by ring]

/-- **Hidden cubes**, with `k` trees along each of `d` directions, and a bound for the place of the first corner. -/
theorem exists_hidden_cube (d k : ℕ) : ∃ x : Fin d → ℕ,
    (∀ c, 0 < x c ∧ x c ≤ ∏ n ∈ range (k ^ d), Nat.nth Nat.Prime n) ∧
    ∀ i : Fin d → Fin k, Hidden fun c => x c + i c := by
  classical
  -- every place `i` in the cube gets its own prime
  let e : (Fin d → Fin k) ≃ Fin (k ^ d) := Fintype.equivFinOfCardEq (by simp)
  let P : (Fin d → Fin k) → ℕ := fun i => Nat.nth Nat.Prime (e i)
  have hP : ∀ i, (P i).Prime := fun i => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hinj : ∀ i j, i ≠ j → (P i).Coprime (P j) := fun i j hij => (Nat.coprime_primes (hP i) (hP j)).2 fun h =>
    hij (e.injective (Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h)))
  -- the product of the primes of the trees whose place in the direction `c` is `j`
  let m : Fin d → Fin k → ℕ := fun c j => ∏ i with i c = j, P i
  have hprod : ∀ c, ∏ j, m c j = ∏ n ∈ range (k ^ d), Nat.nth Nat.Prime n := fun c => by
    rw [Finset.prod_fiberwise, ← Fin.prod_univ_eq_prod_range]
    exact Equiv.prod_comp e fun n : Fin (k ^ d) => Nat.nth Nat.Prime n
  have hx : ∀ c, ∃ x, 0 < x ∧ x ≤ ∏ j, m c j ∧ ∀ j : Fin k, m c j ∣ x + j := fun c =>
    exists_start (m c) (fun j => prod_pos fun i _ => (hP i).pos) fun j j' hj =>
      Nat.Coprime.prod_left fun i hi => Nat.Coprime.prod_right fun i' hi' => hinj i i' fun h =>
        hj ((mem_filter.1 hi).2.symm.trans ((congrFun h c).trans (mem_filter.1 hi').2))
  choose x h0 hb hd using hx
  refine ⟨x, fun c => ⟨h0 c, hprod c ▸ hb c⟩, fun i => hidden_of_prime (fun c => Nat.add_pos_left (h0 c) _) (hP i) ?_⟩
  exact fun c => Dvd.dvd.trans (b := m c (i c)) (dvd_prod_of_mem P (mem_filter.2 ⟨mem_univ i, rfl⟩)) (hd c (i c))

/-- **Hidden squares, and how far out**: the first corner is at most at the product of the first `k²` primes. -/
theorem hidden_square_with_bound (k : ℕ) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
    x ≤ ∏ n ∈ range (k ^ 2), Nat.nth Nat.Prime n ∧ y ≤ ∏ n ∈ range (k ^ 2), Nat.nth Nat.Prime n ∧
    ∀ i < k, ∀ j < k, BlockedFromOrigin (x + i) (y + j) := by
  obtain ⟨x, hx, h⟩ := exists_hidden_cube 2 k
  refine ⟨x 0, x 1, (hx 0).1, (hx 1).1, (hx 0).2, (hx 1).2, fun i hi j hj => ?_⟩
  rw [← hidden_iff_blocked]
  convert h ![⟨i, hi⟩, ⟨j, hj⟩] using 1
  funext c
  fin_cases c <;> rfl

/-- **Beyond every distance `N` there are more of them.** -/
theorem hidden_square_far_out (k N : ℕ) :
    ∃ x y : ℕ, N < x ∧ N < y ∧ ∀ i < k, ∀ j < k, BlockedFromOrigin (x + i) (y + j) := by
  obtain ⟨x, y, hx, hy, h⟩ := exists_hidden_square (N + k)
  refine ⟨x + N, y + N, by omega, by omega, fun i hi j hj => ?_⟩
  rw [add_assoc, add_assoc]
  exact h (N + i) (by omega) (N + j) (by omega)

/-- **Rectangles** of any width and height. -/
theorem hidden_rectangle (w h : ℕ) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ ∀ i < w, ∀ j < h, BlockedFromOrigin (x + i) (y + j) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_hidden_square (max w h)
  exact ⟨x, y, hx, hy, fun i hi j hj => hxy i (lt_max_of_lt_left hi) j (lt_max_of_lt_right hj)⟩

end LeanBoard.Orchard
