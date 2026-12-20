/-!
# The ledger core: one grading function for every project

A ledger is a list of items. Each item has a weight, a credit decided by a plug-in, and the ids
of the items it depends on. The core adds up `weight × effective credit` and compares two
consecutive ledgers. It knows nothing about specs or about Lean.

Checked with Lean 4.37.1: `cd lean && lake env lean Ledger/Core.lean`. Core Lean only, no
`sorry`, no `native_decide`, no new axioms. Every function is executable (`#eval`, `decide`).
The design is in `openspec/changes/proof-provenance/ledger-core.md`.

Ids and hashes. The model is generic in the type `τ` of ids and hashes; it needs only decidable
equality. The examples of section 13 use numbers. The parser of section 12 produces strings, and
section 14 tests the whole path from text to report.

Order. `score` and `regime` take the items in input order, where an item may depend only on
EARLIER items. Internally the list is reversed ("newest first"), so that an item depends only on
its tail and every function is a plain structural recursion. The theorems are about the internal
order. Neither the score nor the regime depends on the order (`order_independent`,
`regime_reorder`).
-/

namespace Ledger

/-- Fixed point: a credit of `scale` is 1.0. Weights are in milli-units by the same convention,
but the core never divides, so the convention is the caller's. -/
def scale : Nat := 1000

structure Item (τ : Type) where
  /-- Declared stable id: the key. -/
  id : τ
  /-- Hash of the item's content now. -/
  hash : τ
  /-- Hash of the content the plug-in's evidence was run against. -/
  seen : τ
  weight : Nat
  /-- Credit from the plug-in, in thousandths. The core clamps it to `scale`. -/
  credit : Nat
  /-- Ids of the items this one depends on. -/
  deps : List τ
deriving Repr, DecidableEq

variable {τ : Type} [DecidableEq τ]
set_option linter.unusedSectionVars false

/-! ## 1. Credit -/

/-- The credit the core accepts: clamped, and 0 when the evidence is for other content. -/
def cred (it : Item τ) : Nat := if it.seen = it.hash then min it.credit scale else 0

theorem cred_le (it : Item τ) : cred it ≤ scale := by unfold cred; split <;> omega

/-- Effective credits of earlier items, newest first. -/
def lookup : List (τ × Nat) → τ → Nat
  | [], _ => 0
  | (k, v) :: t, i => if k = i then v else lookup t i

/-- The smallest value of `f` over the dependencies; `scale` when there are none. -/
def minOver (f : τ → Nat) : List τ → Nat
  | [] => scale
  | d :: ds => min (f d) (minOver f ds)

/-- How an item's own credit combines with the effective credit of what it depends on. -/
abbrev Comb (τ : Type) := (τ → Nat) → Item τ → Nat

/-- THE RULE: the minimum of the item's credit and the effective credit of each dependency. -/
def own : Comb τ := fun f it => min (cred it) (minOver f it.deps)

/-- Alternative 1: all or nothing. An item counts only when every dependency is full. -/
def ownGate : Comb τ := fun f it => if it.deps.all (fun d => decide (scale ≤ f d)) then cred it else 0

def step (f : τ → Nat) (a : Nat) (d : τ) : Nat := a * min (f d) scale / scale

/-- Alternative 2: multiply the credits along the dependencies. -/
def ownProd : Comb τ := fun f it => it.deps.foldl (step f) (cred it)

def tableG (c : Comb τ) : List (Item τ) → List (τ × Nat)
  | [] => []
  | it :: rest => (it.id, c (lookup (tableG c rest)) it) :: tableG c rest

/-- Effective credit of the item with id `i`; 0 when there is no such item. -/
def effG (c : Comb τ) (l : List (Item τ)) (i : τ) : Nat := lookup (tableG c l) i

/-- Sum of `weight × effective credit`, in units of weight/1000. Each item is one term, so an
item that several others depend on is counted once. -/
def earnedG (c : Comb τ) : List (Item τ) → Nat
  | [] => 0
  | it :: rest => it.weight * c (effG c rest) it + earnedG c rest

def total : List (Item τ) → Nat
  | [] => 0
  | it :: rest => it.weight + total rest

def eff : List (Item τ) → τ → Nat := effG own
def earned : List (Item τ) → Nat := earnedG own

theorem effG_cons (c : Comb τ) (it : Item τ) (rest : List (Item τ)) (i : τ) :
    effG c (it :: rest) i = if it.id = i then c (effG c rest) it else effG c rest i := rfl

theorem eff_cons (it : Item τ) (rest : List (Item τ)) (i : τ) :
    eff (it :: rest) i = if it.id = i then own (eff rest) it else eff rest i := rfl

theorem earned_cons (it : Item τ) (rest : List (Item τ)) :
    earned (it :: rest) = it.weight * own (eff rest) it + earned rest := rfl

/-! ## 2. Laws that make a combination rule safe, and the three rules against them -/

structure Lawful (c : Comb τ) : Prop where
  le_cred : ∀ f it, c f it ≤ cred it
  mono : ∀ f g it it', (∀ d, f d ≤ g d) → it.deps = it'.deps → cred it ≤ cred it' →
    c f it ≤ c g it'

theorem minOver_mono {f g : τ → Nat} (h : ∀ d, f d ≤ g d) : ∀ ds, minOver f ds ≤ minOver g ds
  | [] => Nat.le_refl _
  | d :: ds => by
    have h1 := h d
    have h2 := minOver_mono h ds
    simp only [minOver]; omega

theorem lawful_own : Lawful (own (τ := τ)) where
  le_cred _ _ := Nat.min_le_left _ _
  mono f g it it' h hd hc := by
    have := minOver_mono h it.deps
    simp only [own, ← hd]; omega

theorem lawful_ownGate : Lawful (ownGate (τ := τ)) where
  le_cred f it := by unfold ownGate; split <;> omega
  mono f g it it' h hd hc := by
    simp only [ownGate, ← hd]
    by_cases hall : it.deps.all (fun d => decide (scale ≤ f d)) = true
    · have hg : it.deps.all (fun d => decide (scale ≤ g d)) = true := by
        rw [List.all_eq_true] at hall ⊢
        intro d hdm
        have h1 := hall d hdm
        simp only [decide_eq_true_eq] at h1 ⊢
        exact Nat.le_trans h1 (h d)
      simp [hall, hg, hc]
    · simp [hall]

theorem step_le (f : τ → Nat) (a : Nat) (d : τ) : step f a d ≤ a := by
  unfold step
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm scale a]
  exact Nat.mul_le_mul_left a (Nat.min_le_right _ _)

theorem foldl_step_le (f : τ → Nat) : ∀ (ds : List τ) (a : Nat), ds.foldl (step f) a ≤ a
  | [], a => Nat.le_refl a
  | d :: ds, a => Nat.le_trans (foldl_step_le f ds _) (step_le f a d)

theorem foldl_step_mono {f g : τ → Nat} (h : ∀ d, f d ≤ g d) :
    ∀ (ds : List τ) (a b : Nat), a ≤ b → ds.foldl (step f) a ≤ ds.foldl (step g) b
  | [], _, _, hab => hab
  | d :: ds, a, b, hab => foldl_step_mono h ds _ _ (by
      unfold step
      apply Nat.div_le_div_right
      apply Nat.mul_le_mul hab
      have := h d
      omega)

theorem lawful_ownProd : Lawful (ownProd (τ := τ)) where
  le_cred f it := foldl_step_le f it.deps _
  mono f g it it' h hd hc := by
    simp only [ownProd, ← hd]
    exact foldl_step_mono h it.deps _ _ hc

/-- `improves l l'`: same ids, weights and dependencies in the same order, and no accepted
credit went down. The content hash may differ. -/
def improves : List (Item τ) → List (Item τ) → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    a.id == b.id && a.weight == b.weight && a.deps == b.deps && decide (cred a ≤ cred b) &&
      improves as bs
  | _, _ => false

theorem improves_cons {a b : Item τ} {as bs : List (Item τ)} (h : improves (a :: as) (b :: bs) = true) :
    a.id = b.id ∧ a.weight = b.weight ∧ a.deps = b.deps ∧ cred a ≤ cred b ∧ improves as bs = true := by
  simp [improves] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem effG_mono {c : Comb τ} (hc : Lawful c) :
    ∀ l l' : List (Item τ), improves l l' = true → ∀ i, effG c l i ≤ effG c l' i
  | [], [], _, _ => Nat.le_refl _
  | [], _ :: _, h, _ => by simp [improves] at h
  | _ :: _, [], h, _ => by simp [improves] at h
  | a :: as, b :: bs, h, i => by
    obtain ⟨hid, _, hd, hcr, hrest⟩ := improves_cons h
    have ih := effG_mono hc as bs hrest
    rw [effG_cons, effG_cons, hid]
    split
    · exact hc.mono _ _ _ _ ih hd hcr
    · exact ih i

/-- T2, for ANY lawful rule: improving credit never lowers earned, and the total is unchanged. -/
theorem earnedG_mono {c : Comb τ} (hc : Lawful c) :
    ∀ l l' : List (Item τ), improves l l' = true → earnedG c l ≤ earnedG c l' ∧ total l = total l'
  | [], [], _ => ⟨Nat.le_refl _, rfl⟩
  | [], _ :: _, h => by simp [improves] at h
  | _ :: _, [], h => by simp [improves] at h
  | a :: as, b :: bs, h => by
    obtain ⟨_, hw, hd, hcr, hrest⟩ := improves_cons h
    obtain ⟨ih1, ih2⟩ := earnedG_mono hc as bs hrest
    have h1 := hc.mono _ _ a b (effG_mono hc as bs hrest) hd hcr
    have h2 := Nat.mul_le_mul_left a.weight h1
    simp only [earnedG, total, ← hw, ih2]
    exact ⟨by omega, trivial⟩

/-- T1, for any lawful rule: earned is at most the total (times `scale`). -/
theorem earnedG_le {c : Comb τ} (hc : Lawful c) : ∀ l : List (Item τ), earnedG c l ≤ total l * scale
  | [] => by simp [earnedG, total]
  | it :: rest => by
    have ih := earnedG_le hc rest
    have h1 : c (effG c rest) it ≤ scale := Nat.le_trans (hc.le_cred _ _) (cred_le it)
    have h2 := Nat.mul_le_mul_left it.weight h1
    simp only [earnedG, total, Nat.add_mul]; omega

theorem earned_le (l : List (Item τ)) : earned l ≤ total l * scale := earnedG_le lawful_own l

theorem earned_mono (l l' : List (Item τ)) (h : improves l l' = true) :
    earned l ≤ earned l' ∧ total l = total l' := earnedG_mono lawful_own l l' h

/-! ## 3. Facts about the chosen rule (minimum) -/

theorem minOver_le_scale (f : τ → Nat) : ∀ ds, minOver f ds ≤ scale
  | [] => Nat.le_refl _
  | d :: ds => by have := minOver_le_scale f ds; simp only [minOver]; omega

theorem minOver_le_of_mem (f : τ → Nat) : ∀ (ds : List τ) (d : τ), d ∈ ds → minOver f ds ≤ f d
  | [], _, h => by simp at h
  | e :: ds, d, h => by
    simp only [minOver]
    rcases List.mem_cons.1 h with h | h
    · subst h; omega
    · have := minOver_le_of_mem f ds d h; omega

theorem minOver_full (f : τ → Nat) : ∀ ds : List τ, (∀ d ∈ ds, f d = scale) → minOver f ds = scale
  | [], _ => rfl
  | d :: ds, h => by
    have h1 := h d (by simp)
    have h2 := minOver_full f ds (fun e he => h e (by simp [he]))
    simp only [minOver, h1, h2]; omega

theorem own_le_cred (f : τ → Nat) (it : Item τ) : own f it ≤ cred it := Nat.min_le_left _ _

/-- An item never has more effective credit than anything it depends on. -/
theorem own_le_dep (f : τ → Nat) (it : Item τ) (d : τ) (h : d ∈ it.deps) : own f it ≤ f d :=
  Nat.le_trans (Nat.min_le_right _ _) (minOver_le_of_mem f it.deps d h)

def ids (l : List (Item τ)) : List τ := l.map (·.id)

theorem mem_ids_cons (i : τ) (it : Item τ) (rest : List (Item τ)) :
    i ∈ ids (it :: rest) ↔ i = it.id ∨ i ∈ ids rest := by unfold ids; simp

theorem mem_ids_of_mem {l : List (Item τ)} {it : Item τ} (h : it ∈ l) : it.id ∈ ids l :=
  List.mem_map.2 ⟨it, h, rfl⟩

theorem eff_of_not_mem : ∀ (l : List (Item τ)) (i : τ), i ∉ ids l → eff l i = 0
  | [], _, _ => rfl
  | it :: rest, i, h => by
    have h1 : ¬ it.id = i := fun e => h ((mem_ids_cons i it rest).2 (Or.inl e.symm))
    have h2 : i ∉ ids rest := fun m => h ((mem_ids_cons i it rest).2 (Or.inr m))
    simp only [eff_cons, h1, ite_false]; exact eff_of_not_mem rest i h2

theorem total_append : ∀ a b : List (Item τ), total (a ++ b) = total a + total b
  | [], b => by simp [total]
  | it :: a, b => by simp [total, total_append a b]; omega

/-- Context lemma: what stands above a part of the ledger sees that part only through `eff`. -/
theorem ctx {m m' : List (Item τ)} (h : ∀ i, eff m i = eff m' i) : ∀ a : List (Item τ),
    (∀ i, eff (a ++ m) i = eff (a ++ m') i) ∧
    earned (a ++ m) + earned m' = earned (a ++ m') + earned m
  | [] => ⟨h, Nat.add_comm _ _⟩
  | it :: a => by
    obtain ⟨ih1, ih2⟩ := ctx h a
    have hf : eff (a ++ m) = eff (a ++ m') := funext ih1
    refine ⟨fun i => ?_, ?_⟩
    · simp only [List.cons_append, eff_cons, hf]
    · simp only [List.cons_append, earned_cons, hf]; omega

/-- Inserting an item that earns nothing, under a new id, changes no effective credit. -/
theorem eff_insert (b : List (Item τ)) (it : Item τ) (h0 : own (eff b) it = 0) (hfresh : eff b it.id = 0) :
    ∀ i, eff (it :: b) i = eff b i := by
  intro i
  rw [eff_cons]
  split
  · rename_i h; subst h; rw [h0, hfresh]
  · rfl

/-! ## 4. Adding an item that earns nothing -/

/-- Anywhere in the ledger: earned is unchanged and the total grows by the item's weight. -/
theorem add_unearned (a b : List (Item τ)) (it : Item τ) (h0 : own (eff b) it = 0)
    (hfresh : it.id ∉ ids b) :
    earned (a ++ it :: b) = earned (a ++ b) ∧ total (a ++ it :: b) = total (a ++ b) + it.weight := by
  have hctx := (ctx (eff_insert b it h0 (eff_of_not_mem b _ hfresh)) a).2
  have he : earned (it :: b) = earned b := by simp [earned_cons, h0]
  refine ⟨by omega, ?_⟩
  simp only [total_append, total]; omega

/-- T4. So it never raises the percentage (compared by cross-multiplication). -/
theorem add_unearned_not_higher (a b : List (Item τ)) (it : Item τ) (h0 : own (eff b) it = 0)
    (hfresh : it.id ∉ ids b) :
    earned (a ++ it :: b) * total (a ++ b) ≤ earned (a ++ b) * total (a ++ it :: b) := by
  obtain ⟨h1, h2⟩ := add_unearned a b it h0 hfresh
  rw [h1, h2]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-! ## 5. Splitting an open item -/

theorem pieces_inert : ∀ (cs b : List (Item τ)), (∀ c ∈ cs, cred c = 0) → (∀ c ∈ cs, c.id ∉ ids b) →
    (∀ i, eff (cs ++ b) i = eff b i) ∧ earned (cs ++ b) = earned b
  | [], _, _, _ => ⟨fun _ => rfl, rfl⟩
  | c :: cs, b, h0, hf => by
    obtain ⟨ih1, ih2⟩ := pieces_inert cs b (fun x hx => h0 x (by simp [hx])) (fun x hx => hf x (by simp [hx]))
    have hc : own (eff (cs ++ b)) c = 0 := by
      have h1 := own_le_cred (eff (cs ++ b)) c
      have h2 := h0 c (by simp)
      omega
    have hfr : eff (cs ++ b) c.id = 0 := by rw [ih1]; exact eff_of_not_mem b _ (hf c (by simp))
    refine ⟨fun i => ?_, ?_⟩
    · rw [List.cons_append, eff_insert (cs ++ b) c hc hfr i]; exact ih1 i
    · simp only [List.cons_append, earned_cons, hc, ih2]; omega

/-- T3. An item `x` that earns nothing is replaced by `x'` (same id, depending on everything
`x` did and on the new pieces `cs`) plus the pieces, which are open and have new ids. If the
weights add up, neither earned nor the total changes: a split earns nothing by itself. -/
theorem split_invariant (a b cs : List (Item τ)) (x x' : Item τ)
    (hx : own (eff b) x = 0) (hid : x'.id = x.id)
    (hdeps : x'.deps = x.deps ++ ids cs) (hne : cs ≠ [])
    (hcs : ∀ c ∈ cs, cred c = 0) (hfresh : ∀ c ∈ cs, c.id ∉ ids b)
    (hw : x'.weight + total cs = x.weight) :
    earned (a ++ x' :: (cs ++ b)) = earned (a ++ x :: b) ∧
    total (a ++ x' :: (cs ++ b)) = total (a ++ x :: b) := by
  obtain ⟨hp1, hp2⟩ := pieces_inert cs b hcs hfresh
  have hx' : own (eff (cs ++ b)) x' = 0 := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons c cs' =>
      have hmem : c.id ∈ x'.deps := by rw [hdeps]; simp [ids]
      have h1 := own_le_dep (eff (c :: cs' ++ b)) x' c.id hmem
      have h2 : eff (c :: cs' ++ b) c.id = 0 := by
        rw [hp1]; exact eff_of_not_mem b _ (hfresh c (by simp))
      omega
  have hpt : ∀ i, eff (x :: b) i = eff (x' :: (cs ++ b)) i := by
    intro i
    rw [eff_cons, eff_cons, hid]
    split
    · rw [hx, hx']
    · exact (hp1 i).symm
  have hctx := (ctx hpt a).2
  have e1 : earned (x :: b) = earned b := by simp [earned_cons, hx]
  have e2 : earned (x' :: (cs ++ b)) = earned b := by simp [earned_cons, hx', hp2]
  refine ⟨by omega, ?_⟩
  simp only [total_append, total]; omega

/-- Equal shares of `w` among `k` parts, by integer division, smallest first. -/
def shares : Nat → Nat → List Nat
  | _, 0 => []
  | w, k + 1 => w / (k + 1) :: shares (w - w / (k + 1)) k

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem shares_length : ∀ w k, (shares w k).length = k
  | _, 0 => rfl
  | w, k + 1 => by simp [shares, shares_length _ k]

/-- Nothing is gained or lost by the division. -/
theorem shares_sum : ∀ w k, 0 < k → sum (shares w k) = w
  | w, 1, _ => by simp [shares, sum]
  | w, k + 1 + 1, _ => by
    have ih := shares_sum (w - w / (k + 1 + 1)) (k + 1) (Nat.succ_pos k)
    have hle : w / (k + 1 + 1) ≤ w := Nat.div_le_self _ _
    rw [shares, sum, ih]; omega

/-- With at least one unit per part, no share is zero. -/
theorem shares_pos : ∀ w k, k ≤ w → ∀ s ∈ shares w k, 0 < s
  | _, 0, _, s, hs => by simp [shares] at hs
  | w, k + 1, hk, s, hs => by
    rw [shares] at hs
    rcases List.mem_cons.1 hs with h | h
    · subst h; exact Nat.div_pos hk (Nat.succ_pos k)
    · refine shares_pos (w - w / (k + 1)) k ?_ s h
      have h1 : 1 ≤ w - k := by omega
      have h2 : w / (k + 1) ≤ w - k := by
        apply Nat.div_le_of_le_mul
        have h3 := Nat.mul_le_mul_left k h1
        rw [Nat.succ_mul]; omega
      omega

/-! ## 6. A full score -/

/-- Strict input, newest first: positive weight, a new id, and every dependency already
declared. The last condition makes the dependencies a DAG. -/
def wf : List (Item τ) → Bool
  | [] => true
  | it :: rest =>
    decide (0 < it.weight) && decide (it.id ∉ ids rest) &&
      it.deps.all (fun d => decide (d ∈ ids rest)) && wf rest

theorem wf_cons {it : Item τ} {rest : List (Item τ)} (h : wf (it :: rest) = true) :
    0 < it.weight ∧ it.id ∉ ids rest ∧ (∀ d ∈ it.deps, d ∈ ids rest) ∧ wf rest = true := by
  simp [wf] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem eff_full : ∀ l : List (Item τ), wf l = true → (∀ it ∈ l, cred it = scale) →
    ∀ i ∈ ids l, eff l i = scale
  | [], _, _, i, hi => by simp [ids] at hi
  | it :: rest, hwf, hall, i, hi => by
    obtain ⟨_, _, hd, hrest⟩ := wf_cons hwf
    have ih := eff_full rest hrest (fun x hx => hall x (by simp [hx]))
    rw [eff_cons]
    split
    · have h1 := minOver_full (eff rest) it.deps (fun d hdm => ih d (hd d hdm))
      have h2 := hall it (by simp)
      simp only [own, h1, h2]; omega
    · rename_i hne
      rcases (mem_ids_cons i it rest).1 hi with h | h
      · exact absurd h.symm hne
      · exact ih i h

theorem earned_full : ∀ l : List (Item τ), wf l = true → (∀ it ∈ l, cred it = scale) →
    earned l = total l * scale
  | [], _, _ => by simp [earned, earnedG, total]
  | it :: rest, hwf, hall => by
    obtain ⟨_, _, hd, hrest⟩ := wf_cons hwf
    have ih := earned_full rest hrest (fun x hx => hall x (by simp [hx]))
    have h1 := minOver_full (eff rest) it.deps
      (fun d hdm => eff_full rest hrest (fun x hx => hall x (by simp [hx])) d (hd d hdm))
    have h2 := hall it (by simp)
    have h3 : own (eff rest) it = scale := by simp only [own, h1, h2]; omega
    simp only [earned_cons, total, h3, ih, Nat.add_mul]

theorem full_only : ∀ l : List (Item τ), (∀ it ∈ l, 0 < it.weight) → earned l = total l * scale →
    ∀ it ∈ l, cred it = scale
  | [], _, _, it, hit => by simp at hit
  | x :: rest, hpos, he, it, hit => by
    have hle := earned_le rest
    have h1 : own (eff rest) x ≤ scale := Nat.le_trans (own_le_cred _ _) (cred_le x)
    have h2 := Nat.mul_le_mul_left x.weight h1
    simp only [earned_cons, total, Nat.add_mul] at he
    have h3 : x.weight * own (eff rest) x = x.weight * scale := by omega
    have h4 : earned rest = total rest * scale := by omega
    rcases List.mem_cons.1 hit with h | h
    · subst h
      have h5 := Nat.eq_of_mul_eq_mul_left (hpos it (by simp)) h3
      have h6 := own_le_cred (eff rest) it
      have h7 := cred_le it
      omega
    · exact full_only rest (fun y hy => hpos y (by simp [hy])) h4 it h

theorem wf_pos : ∀ l : List (Item τ), wf l = true → ∀ it ∈ l, 0 < it.weight
  | [], _, it, hit => by simp at hit
  | x :: rest, h, it, hit => by
    obtain ⟨h1, _, _, h4⟩ := wf_cons h
    rcases List.mem_cons.1 hit with e | e
    · subst e; exact h1
    · exact wf_pos rest h4 it e

/-- T5. On strict input the score is full exactly when every item has full, current credit. -/
theorem full_iff (l : List (Item τ)) (h : wf l = true) :
    earned l = total l * scale ↔ ∀ it ∈ l, cred it = scale :=
  ⟨full_only l (wf_pos l h), earned_full l h⟩

/-! ## 7. A changed content hash -/

/-- No credit survives a content change: if the evidence is not for the content the item has
now, the core accepts no credit, whatever the plug-in reports. -/
theorem stale_no_credit (it : Item τ) (h : it.seen ≠ it.hash) : cred it = 0 := by simp [cred, h]

/-- The same as a transition: `x` was measured on its content; `y` is the same item with other
content and the old evidence. Then `y` has no credit and earns nothing, in any ledger. -/
theorem no_credit_survives (x y : Item τ) (hx : x.seen = x.hash) (hy : y.seen = x.seen)
    (hchg : y.hash ≠ x.hash) (f : τ → Nat) : cred y = 0 ∧ own f y = 0 := by
  have h0 : cred y = 0 := stale_no_credit y (by rw [hy, hx]; exact fun e => hchg e.symm)
  have := own_le_cred f y
  exact ⟨h0, by omega⟩

/-- Once the evidence is re-run on the new content, the plug-in's credit counts again. -/
theorem fresh_credit (it : Item τ) (h : it.seen = it.hash) : cred it = min it.credit scale := by
  simp [cred, h]

theorem deps_declared : ∀ l : List (Item τ), wf l = true → ∀ it ∈ l, ∀ d ∈ it.deps, d ∈ ids l
  | [], _, it, hit, _, _ => by simp at hit
  | x :: rest, h, it, hit, d, hd => by
    obtain ⟨_, _, h3, h4⟩ := wf_cons h
    refine (mem_ids_cons d x rest).2 (Or.inr ?_)
    rcases List.mem_cons.1 hit with e | e
    · subst e; exact h3 d hd
    · have := deps_declared rest h4 it e d hd
      rcases (mem_ids_cons d _ _).1 ((mem_ids_cons d x rest).2 (Or.inr this)) with _ | h'
      · exact this
      · exact h'

/-- What it does to dependents: an item that depends on an item with no effective credit has no
effective credit either. Applied repeatedly, everything above a changed item earns nothing until
the changed item's evidence is re-run. The dependents' own credit is not touched. -/
theorem blocked_by_dep : ∀ l : List (Item τ), wf l = true → ∀ it ∈ l, ∀ d ∈ it.deps,
    eff l d = 0 → eff l it.id = 0
  | [], _, it, hit, _, _, _ => by simp at hit
  | x :: rest, h, it, hit, d, hd, h0 => by
    obtain ⟨_, h2, h3, h4⟩ := wf_cons h
    rcases List.mem_cons.1 hit with e | e
    · subst e
      have hne : ¬ it.id = d := fun e' => h2 (e' ▸ h3 d hd)
      simp only [eff_cons, hne, ite_false] at h0
      simp only [eff_cons, ite_true]
      have := own_le_dep (eff rest) it d hd
      omega
    · have hdr : d ∈ ids rest := deps_declared rest h4 it e d hd
      have hne : ¬ x.id = d := fun e' => h2 (e' ▸ hdr)
      have hne' : ¬ x.id = it.id := fun e' => h2 (e' ▸ mem_ids_of_mem e)
      simp only [eff_cons, hne, ite_false] at h0
      simp only [eff_cons, hne', ite_false]
      exact blocked_by_dep rest h4 it e d hd h0

/-! ## 8. The flat case, and the earlier score function -/

/-- With no dependencies the score is the plain weighted sum. -/
theorem flat_sum : ∀ l : List (Item τ), (∀ it ∈ l, it.deps = []) →
    earned l = sum (l.map (fun it => it.weight * cred it))
  | [], _ => rfl
  | it :: rest, h => by
    have ih := flat_sum rest (fun x hx => h x (by simp [hx]))
    have h1 := cred_le it
    simp only [earned_cons, own, h it (by simp), minOver, List.map, sum, ih]
    congr 2; omega

/- The model of `tillandsias-plan score-checks` from `centicolons.md`, Appendix A, copied. -/
namespace Legacy

structure Ob where
  id : Nat
  weight : Nat
  state : Nat
  need : Nat
  tomb : Bool

def Ob.live (o : Ob) : Bool := !o.tomb
def Ob.earns (o : Ob) : Bool := !o.tomb && decide (o.need ≤ o.state)

def den : List Ob → Nat
  | [] => 0
  | o :: os => (if o.live then o.weight else 0) + den os

def earned : List Ob → Nat
  | [] => 0
  | o :: os => (if o.earns then o.weight else 0) + earned os

end Legacy

/-- An old obligation as an item: no dependencies, credit 0 or full. -/
def ofOb (o : Legacy.Ob) : Item Nat := ⟨o.id, 0, 0, o.weight, if o.earns then scale else 0, []⟩

/-- T6. Without tombstones the new core gives the old score, times `scale`. (The old function
skipped tombstoned obligations; the new core has no tombstones.) -/
theorem flat_agrees : ∀ l : List Legacy.Ob, (∀ o ∈ l, o.tomb = false) →
    total (l.map ofOb) = Legacy.den l ∧ earned (l.map ofOb) = Legacy.earned l * scale
  | [], _ => ⟨rfl, by simp [earned, earnedG, Legacy.earned]⟩
  | o :: os, h => by
    obtain ⟨ih1, ih2⟩ := flat_agrees os (fun x hx => h x (by simp [hx]))
    have ht := h o (by simp)
    refine ⟨by simp [total, ofOb, Legacy.den, Legacy.Ob.live, ht, ← ih1], ?_⟩
    simp only [List.map, earned_cons, ih2, Legacy.earned, Nat.add_mul]
    cases he : o.earns <;> simp [own, cred, ofOb, he, minOver]

/-! ## 9. Order-free facts: the score does not depend on the order of the lines -/

theorem ids_nodup : ∀ l : List (Item τ), wf l = true → (ids l).Nodup
  | [], _ => List.nodup_nil
  | x :: r, h => by
    obtain ⟨_, h2, _, h4⟩ := wf_cons h
    show (x.id :: ids r).Nodup
    exact List.nodup_cons.2 ⟨h2, ids_nodup r h4⟩

theorem exists_of_mem_ids {l : List (Item τ)} {i : τ} (h : i ∈ ids l) : ∃ y ∈ l, y.id = i := by
  obtain ⟨y, hy, hid⟩ := List.mem_map.1 h
  exact ⟨y, hy, hid⟩

theorem eff_cons_of_mem {x : Item τ} {r : List (Item τ)} {d : τ} (hx : x.id ∉ ids r) (hd : d ∈ ids r) :
    eff (x :: r) d = eff r d := by
  have hne : ¬ x.id = d := fun e => hx (e ▸ hd)
  simp only [eff_cons, hne, ite_false]

theorem minOver_congr_mem {f g : τ → Nat} : ∀ ds : List τ, (∀ d ∈ ds, f d = g d) →
    minOver f ds = minOver g ds
  | [], _ => rfl
  | d :: ds, h => by
    simp only [minOver, h d (by simp), minOver_congr_mem ds (fun e he => h e (by simp [he]))]

/-- Larger sets of dependencies and smaller values can only lower the minimum. -/
theorem minOver_le_minOver {f g : τ → Nat} (es : List τ) : ∀ ds : List τ,
    (∀ d ∈ ds, ∃ e ∈ es, f e ≤ g d) → minOver f es ≤ minOver g ds
  | [], _ => minOver_le_scale f es
  | d :: ds, h => by
    obtain ⟨e, he, hle⟩ := h d (by simp)
    have h1 := minOver_le_of_mem f es e he
    have h2 := minOver_le_minOver es ds (fun x hx => h x (by simp [hx]))
    simp only [minOver]; omega

/-- The defining equation, free of order: an item's effective credit is the minimum of its own
credit and the effective credit of its dependencies, all read from the whole ledger. -/
theorem eff_fix : ∀ l : List (Item τ), wf l = true → ∀ it ∈ l, eff l it.id = own (eff l) it
  | [], _, it, hit => by simp at hit
  | x :: r, h, it, hit => by
    obtain ⟨_, h2, h3, h4⟩ := wf_cons h
    rcases List.mem_cons.1 hit with e | e
    · subst e
      have hc := minOver_congr_mem (f := eff r) (g := eff (it :: r)) it.deps
        (fun d hd => (eff_cons_of_mem h2 (h3 d hd)).symm)
      simp only [eff_cons, ite_true, own, hc]
    · have hc := minOver_congr_mem (f := eff r) (g := eff (x :: r)) it.deps
        (fun d hd => (eff_cons_of_mem h2 (deps_declared r h4 it e d hd)).symm)
      rw [eff_cons_of_mem h2 (mem_ids_of_mem e), eff_fix r h4 it e]
      simp only [own, hc]

/-- If every item of `b` is still in `cur`, with at least its dependencies and no more accepted
credit, then no effective credit is higher in `cur`. The two orders need not agree. -/
theorem eff_le_of_keeps (cur : List (Item τ)) (hcur : wf cur = true) : ∀ b : List (Item τ), wf b = true →
    (∀ x ∈ b, ∃ y ∈ cur, y.id = x.id ∧ (∀ d ∈ x.deps, d ∈ y.deps) ∧ cred y ≤ cred x) →
    ∀ x ∈ b, eff cur x.id ≤ eff b x.id
  | [], _, _, x, hx => by simp at hx
  | x :: r, h, hk, z, hz => by
    obtain ⟨_, h2, h3, h4⟩ := wf_cons h
    have ih := eff_le_of_keeps cur hcur r h4 (fun w hw => hk w (by simp [hw]))
    rcases List.mem_cons.1 hz with e | e
    · subst e
      obtain ⟨y, hy, hid, hd, hc⟩ := hk z (by simp)
      have hm := minOver_le_minOver (f := eff cur) (g := eff r) y.deps z.deps (fun d hdm => by
        obtain ⟨w, hw, hwd⟩ := exists_of_mem_ids (h3 d hdm)
        exact ⟨d, hd d hdm, hwd ▸ ih w hw⟩)
      rw [← hid, eff_fix cur hcur y hy, hid]
      simp only [eff_cons, ite_true, own]; omega
    · rw [eff_cons_of_mem h2 (mem_ids_of_mem e)]; exact ih z e

def sumBy (g : τ → Nat) : List τ → Nat
  | [] => 0
  | i :: is => g i + sumBy g is

/-- Weight of the item with id `i`; 0 when there is none. -/
def wt : List (Item τ) → τ → Nat
  | [], _ => 0
  | x :: r, i => if x.id = i then x.weight else wt r i

/-- What the item with id `i` adds to `earned`. -/
def contrib (l : List (Item τ)) (i : τ) : Nat := wt l i * eff l i

theorem sumBy_congr_mem {f g : τ → Nat} : ∀ c : List τ, (∀ i ∈ c, f i = g i) → sumBy f c = sumBy g c
  | [], _ => rfl
  | i :: c, h => by
    simp only [sumBy, h i (by simp), sumBy_congr_mem c (fun j hj => h j (by simp [hj]))]

theorem sumBy_mono_mem {f g : τ → Nat} : ∀ c : List τ, (∀ i ∈ c, f i ≤ g i) → sumBy f c ≤ sumBy g c
  | [], _ => Nat.le_refl _
  | i :: c, h => by
    have h1 := h i (by simp)
    have h2 := sumBy_mono_mem c (fun j hj => h j (by simp [hj]))
    simp only [sumBy]; omega

theorem wt_of_not_mem : ∀ (l : List (Item τ)) (i : τ), i ∉ ids l → wt l i = 0
  | [], _, _ => rfl
  | x :: r, i, h => by
    have h1 : ¬ x.id = i := fun e => h ((mem_ids_cons i x r).2 (Or.inl e.symm))
    have h2 : i ∉ ids r := fun m => h ((mem_ids_cons i x r).2 (Or.inr m))
    simp only [wt, h1, ite_false]; exact wt_of_not_mem r i h2

theorem wt_of_mem : ∀ l : List (Item τ), wf l = true → ∀ y ∈ l, wt l y.id = y.weight
  | [], _, y, hy => by simp at hy
  | x :: r, h, y, hy => by
    obtain ⟨_, h2, _, h4⟩ := wf_cons h
    rcases List.mem_cons.1 hy with e | e
    · subst e; simp [wt]
    · have hne : ¬ x.id = y.id := fun e' => h2 (e' ▸ mem_ids_of_mem e)
      simp only [wt, hne, ite_false]; exact wt_of_mem r h4 y e

theorem total_by_id : ∀ l : List (Item τ), wf l = true → total l = sumBy (wt l) (ids l)
  | [], _ => rfl
  | x :: r, h => by
    obtain ⟨_, h2, _, h4⟩ := wf_cons h
    have hc := sumBy_congr_mem (f := wt (x :: r)) (g := wt r) (ids r) (fun i hi => by
      have hne : ¬ x.id = i := fun e => h2 (e ▸ hi)
      simp only [wt, hne, ite_false])
    show x.weight + total r = wt (x :: r) x.id + sumBy (wt (x :: r)) (ids r)
    rw [hc, ← total_by_id r h4]; simp [wt]

theorem earned_by_id : ∀ l : List (Item τ), wf l = true → earned l = sumBy (contrib l) (ids l)
  | [], _ => rfl
  | x :: r, h => by
    obtain ⟨_, h2, _, h4⟩ := wf_cons h
    have hc := sumBy_congr_mem (f := contrib (x :: r)) (g := contrib r) (ids r) (fun i hi => by
      have hne : ¬ x.id = i := fun e => h2 (e ▸ hi)
      simp only [contrib, wt, eff_cons, hne, ite_false])
    show earned (x :: r) = sumBy (contrib (x :: r)) (x.id :: ids r)
    simp only [sumBy, hc, ← earned_by_id r h4, earned_cons, contrib, wt, eff_cons, ite_true]

/-- `c` without the id `i`. -/
def without (i : τ) : List τ → List τ
  | [] => []
  | j :: c => if j = i then without i c else j :: without i c

theorem mem_without (i j : τ) : ∀ c : List τ, j ∈ without i c ↔ j ∈ c ∧ j ≠ i
  | [] => by simp [without]
  | k :: c => by
    have ih := mem_without i j c
    by_cases e : k = i
    · simp only [without, e, ite_true, ih, List.mem_cons]
      exact ⟨fun h => ⟨Or.inr h.1, h.2⟩, fun h => ⟨h.1.resolve_left h.2, h.2⟩⟩
    · simp only [without, e, ite_false, List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun h1 => ⟨Or.inl h1, h1 ▸ e⟩) (fun h1 => ⟨Or.inr h1.1, h1.2⟩),
        fun h => h.1.elim Or.inl (fun h1 => Or.inr ⟨h1, h.2⟩)⟩

theorem without_of_not_mem (i : τ) : ∀ c : List τ, i ∉ c → without i c = c
  | [], _ => rfl
  | j :: c, h => by
    have h1 : ¬ j = i := fun e => h (by simp [e])
    have h2 : i ∉ c := fun m => h (by simp [m])
    simp only [without, h1, ite_false, without_of_not_mem i c h2]

theorem sumBy_remove (B : τ → Nat) (i : τ) : ∀ c : List τ, c.Nodup →
    sumBy B c ≤ B i + sumBy B (without i c)
  | [], _ => Nat.zero_le _
  | j :: c, h => by
    obtain ⟨hj, hc⟩ := List.nodup_cons.1 h
    by_cases e : j = i
    · subst e
      simp only [without, ite_true, sumBy, without_of_not_mem j c hj]; omega
    · have ih := sumBy_remove B i c hc
      simp only [without, e, ite_false, sumBy]; omega

theorem nodup_without (i : τ) : ∀ c : List τ, c.Nodup → (without i c).Nodup
  | [], _ => List.nodup_nil
  | j :: c, h => by
    obtain ⟨hj, hc⟩ := List.nodup_cons.1 h
    have ih := nodup_without i c hc
    by_cases e : j = i
    · simpa only [without, e, ite_true] using ih
    · simp only [without, e, ite_false]
      exact List.nodup_cons.2 ⟨fun m => hj ((mem_without i j c).1 m).1, ih⟩

/-- A sum over distinct ids is at most the sum over any list that has every id that counts. -/
theorem sumBy_le_of_nodup (B : τ → Nat) : ∀ (q c : List τ), c.Nodup →
    (∀ j ∈ c, j ∉ q → B j = 0) → sumBy B c ≤ sumBy B q
  | [], c, _, h => by
    have h0 := sumBy_congr_mem (f := B) (g := fun _ => 0) c (fun j hj => h j hj (by simp))
    have hz : ∀ c : List τ, sumBy (fun _ => 0) c = 0 := by
      intro c; induction c with
      | nil => rfl
      | cons _ _ ih => simp [sumBy, ih]
    rw [h0, hz]; exact Nat.zero_le _
  | i :: q, c, hnd, h => by
    have h1 := sumBy_remove B i c hnd
    have h2 := sumBy_le_of_nodup B q (without i c) (nodup_without i c hnd)
      (fun j hj hq => by
        obtain ⟨hjc, hji⟩ := (mem_without i j c).1 hj
        exact h j hjc (fun m => by
          rcases List.mem_cons.1 m with e | e
          · exact hji e
          · exact hq e))
    simp only [sumBy]; omega

/-- NO GAIN. If every earlier item is still there with at least its dependencies, no more
weight (the same weight if it was earning) and no more accepted credit, and every new item has
no accepted credit, then earned did not rise. The two ledgers may be in different orders. -/
theorem no_gain (p cur : List (Item τ)) (hp : wf p = true) (hc : wf cur = true)
    (hkeep : ∀ x ∈ p, ∃ y ∈ cur, y.id = x.id ∧ (∀ d ∈ x.deps, d ∈ y.deps) ∧ cred y ≤ cred x ∧
      y.weight ≤ x.weight ∧ (eff p x.id ≠ 0 → y.weight = x.weight))
    (hnew : ∀ y ∈ cur, y.id ∉ ids p → cred y = 0) : earned cur ≤ earned p := by
  have hQ := eff_le_of_keeps cur hc p hp (fun x hx => by
    obtain ⟨y, hy, hid, hd, hcr, _⟩ := hkeep x hx
    exact ⟨y, hy, hid, hd, hcr⟩)
  have hterm : ∀ i ∈ ids cur, contrib cur i ≤ contrib p i := by
    intro i hi
    by_cases hip : i ∈ ids p
    · obtain ⟨x, hx, hxi⟩ := exists_of_mem_ids hip
      obtain ⟨y, hy, hid, _, _, hw, hw'⟩ := hkeep x hx
      have h1 := hQ x hx
      have e1 : wt cur x.id = y.weight := hid ▸ wt_of_mem cur hc y hy
      have e2 : wt p x.id = x.weight := wt_of_mem p hp x hx
      subst hxi
      simp only [contrib, e1, e2]
      by_cases h0 : eff p x.id = 0
      · have : eff cur x.id = 0 := by omega
        simp [this]
      · rw [hw' h0]; exact Nat.mul_le_mul_left _ h1
    · obtain ⟨y, hy, hyi⟩ := exists_of_mem_ids hi
      subst hyi
      have h1 := hnew y hy hip
      have h2 := own_le_cred (eff cur) y
      have h3 := eff_fix cur hc y hy
      have : eff cur y.id = 0 := by omega
      simp [contrib, this]
  rw [earned_by_id cur hc, earned_by_id p hp]
  exact Nat.le_trans (sumBy_mono_mem (ids cur) hterm)
    (sumBy_le_of_nodup (contrib p) (ids p) (ids cur) (ids_nodup cur hc)
      (fun j _ hj => by simp [contrib, wt_of_not_mem p j hj]))

/-- ORDER INDEPENDENCE. Two strict ledgers with the same items give the same score. -/
theorem order_independent (l l' : List (Item τ)) (h : wf l = true) (h' : wf l' = true)
    (hm : ∀ x, x ∈ l ↔ x ∈ l') : earned l = earned l' ∧ total l = total l' := by
  have hids : ∀ i, i ∈ ids l ↔ i ∈ ids l' := fun i =>
    ⟨fun hi => by obtain ⟨y, hy, e⟩ := exists_of_mem_ids hi; exact e ▸ mem_ids_of_mem ((hm y).1 hy),
     fun hi => by obtain ⟨y, hy, e⟩ := exists_of_mem_ids hi; exact e ▸ mem_ids_of_mem ((hm y).2 hy)⟩
  have a := no_gain l l' h h'
    (fun x hx => ⟨x, (hm x).1 hx, rfl, fun _ hd => hd, Nat.le_refl _, Nat.le_refl _, fun _ => rfl⟩)
    (fun y hy hn => absurd (mem_ids_of_mem ((hm y).2 hy)) hn)
  have b := no_gain l' l h' h
    (fun x hx => ⟨x, (hm x).2 hx, rfl, fun _ hd => hd, Nat.le_refl _, Nat.le_refl _, fun _ => rfl⟩)
    (fun y hy hn => absurd (mem_ids_of_mem ((hm y).1 hy)) hn)
  have hwt : ∀ i, wt l i = wt l' i := by
    intro i
    by_cases hi : i ∈ ids l
    · obtain ⟨y, hy, e⟩ := exists_of_mem_ids hi
      subst e; rw [wt_of_mem l h y hy, wt_of_mem l' h' y ((hm y).1 hy)]
    · rw [wt_of_not_mem l i hi, wt_of_not_mem l' i (fun m => hi ((hids i).2 m))]
  have t1 := sumBy_le_of_nodup (wt l) (ids l') (ids l) (ids_nodup l h)
    (fun j hj hn => absurd ((hids j).1 hj) hn)
  have t2 := sumBy_le_of_nodup (wt l) (ids l) (ids l') (ids_nodup l' h')
    (fun j hj hn => absurd ((hids j).2 hj) hn)
  have t3 := sumBy_congr_mem (f := wt l) (g := wt l') (ids l') (fun i _ => hwt i)
  refine ⟨by omega, ?_⟩
  rw [total_by_id l h, total_by_id l' h']; omega

/-! ## 10. Comparing two consecutive ledgers -/

inductive Regime
  | same | refined | replanned | unmeasured
deriving Repr, DecidableEq

def key (it : Item τ) : τ × τ × Nat × List τ := (it.id, it.hash, it.weight, it.deps)

def find (l : List (Item τ)) (i : τ) : Option (Item τ) := l.find? (fun y => y.id == i)

/-- Strict input: not empty, well formed, and small enough that every sum fits in 64 bits. -/
def valid (l : List (Item τ)) : Bool := !l.isEmpty && wf l && decide (total l * scale < 2 ^ 64)

/-- `x` of the earlier ledger is still there, depends on at least what it did, and has the same
weight, or a smaller one if it was earning nothing (it was split). Its hash may have changed:
then its credit is gone by `stale_no_credit` until the evidence is re-run. -/
def keeps (p cur : List (Item τ)) (x : Item τ) : Bool :=
  match find cur x.id with
  | none => false
  | some y =>
    x.deps.all (fun d => decide (d ∈ y.deps)) &&
      (y.weight == x.weight || (eff p x.id == 0 && decide (y.weight ≤ x.weight)))

def lookupL : List (τ × List τ) → τ → List τ
  | [], _ => []
  | (k, v) :: t, i => if k = i then v else lookupL t i

/-- For each item, the new items below it that are reached through new items only. -/
def underTable (isNew : τ → Bool) : List (Item τ) → List (τ × List τ)
  | [] => []
  | it :: rest =>
    let t := underTable isNew rest
    (it.id, (it.deps.foldl (fun acc d => if isNew d then d :: lookupL t d ++ acc else acc) []).eraseDups) :: t

def under (isNew : τ → Bool) (l : List (Item τ)) (i : τ) : List τ := lookupL (underTable isNew l) i

/-- The items that gave up weight: (id, weight before, weight after). -/
def donors (p cur : List (Item τ)) : List (τ × Nat × Nat) :=
  (p.filter (fun x => decide (wt cur x.id < x.weight))).map (fun x => (x.id, x.weight, wt cur x.id))

/-- A fixed budget per parent. No donor gave up more weight than the new items below it hold,
and every new item is below some donor. With the unchanged total this means that weight only
moves from an item to new items it depends on. -/
def funded (p cur : List (Item τ)) : Bool :=
  let isNew := fun i => decide (i ∉ ids p)
  let ds := donors p cur
  ds.all (fun d => decide (d.2.1 - d.2.2 ≤ sumBy (wt cur) (under isNew cur d.1))) &&
    cur.all (fun y => !isNew y.id || ds.any (fun d => (under isNew cur d.1).contains y.id))

/-- Every new item arrives with no accepted credit. -/
def newOpen (p cur : List (Item τ)) : Bool :=
  cur.all (fun y => decide (y.id ∈ ids p) || cred y == 0)

theorem find_some {l : List (Item τ)} {i : τ} {y : Item τ} (h : find l i = some y) : y ∈ l ∧ y.id = i := by
  unfold find at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨h1, by simpa using h2⟩

theorem find_of_mem : ∀ l : List (Item τ), wf l = true → ∀ x ∈ l, find l x.id = some x
  | [], _, x, hx => by simp at hx
  | a :: r, h, x, hx => by
    obtain ⟨_, h2, _, h4⟩ := wf_cons h
    rcases List.mem_cons.1 hx with e | e
    · subst e; simp [find]
    · have hne : ¬ a.id = x.id := fun e' => h2 (e' ▸ mem_ids_of_mem e)
      have ih := find_of_mem r h4 x e
      unfold find at ih ⊢
      simp [hne, ih]

/-- `x` has a twin in `l`: an item with the same id, hash, weight and dependencies. -/
def twin (l : List (Item τ)) (x : Item τ) : Bool :=
  match find l x.id with
  | none => false
  | some y => key y == key x

/-- The two ledgers hold the same items, in any order. Credit and evidence may differ. -/
def sameItems (p cur : List (Item τ)) : Bool := p.all (twin cur) && cur.all (twin p)

theorem twin_spec {l : List (Item τ)} {x : Item τ} (h : twin l x = true) :
    ∃ y ∈ l, y.id = x.id ∧ y.hash = x.hash ∧ y.weight = x.weight ∧ y.deps = x.deps := by
  unfold twin at h
  split at h
  · exact absurd h (by simp)
  · rename_i y hf
    have hk : key y = key x := eq_of_beq h
    simp only [key, Prod.mk.injEq] at hk
    exact ⟨y, (find_some hf).1, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2⟩

theorem twin_of_key {l : List (Item τ)} (h : wf l = true) {x y : Item τ} (hy : y ∈ l)
    (hk : key y = key x) : twin l x = true := by
  have hid : y.id = x.id := by simp only [key, Prod.mk.injEq] at hk; exact hk.1
  have hf := find_of_mem l h y hy
  rw [hid] at hf
  simp [twin, hf, hk]

/-- Internal order (newest first). -/
def regimeI (prev : Option (List (Item τ))) (cur : List (Item τ)) : Regime :=
  match prev with
  | none => .unmeasured
  | some p =>
    if !(valid p && valid cur) then .unmeasured
    else if sameItems p cur then .same
    else if total p == total cur && p.all (keeps p cur) && newOpen p cur && funded p cur then .refined
    else .replanned

theorem valid_wf {l : List (Item τ)} (h : valid l = true) : wf l = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.1.2

/-- THE REGIME DOES NOT DEPEND ON ORDER. If each ledger has, for every item of the other, an
item with the same id, hash, weight and dependencies, the regime is `same`. -/
theorem regime_same_of_keys {p cur : List (Item τ)} (hp : valid p = true) (hc : valid cur = true)
    (h1 : ∀ x ∈ p, ∃ y ∈ cur, key y = key x) (h2 : ∀ y ∈ cur, ∃ x ∈ p, key x = key y) :
    regimeI (some p) cur = .same := by
  have hs : sameItems p cur = true := by
    simp only [sameItems, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun x hx => by obtain ⟨y, hy, hk⟩ := h1 x hx; exact twin_of_key (valid_wf hc) hy hk,
      fun y hy => by obtain ⟨x, hx, hk⟩ := h2 y hy; exact twin_of_key (valid_wf hp) hx hk⟩
  simp [regimeI, hp, hc, hs]

/-- A pure reordering of the same items is `same`. -/
theorem regime_reorder {p cur : List (Item τ)} (hp : valid p = true) (hc : valid cur = true)
    (hm : ∀ x, x ∈ p ↔ x ∈ cur) : regimeI (some p) cur = .same :=
  regime_same_of_keys hp hc (fun x hx => ⟨x, (hm x).1 hx, rfl⟩) (fun y hy => ⟨y, (hm y).2 hy, rfl⟩)

theorem regime_cases {p cur : List (Item τ)}
    (h : regimeI (some p) cur = .same ∨ regimeI (some p) cur = .refined) :
    wf p = true ∧ wf cur = true ∧
    (((∀ x ∈ p, twin cur x = true) ∧ (∀ y ∈ cur, twin p y = true)) ∨
      (total p = total cur ∧ (∀ x ∈ p, keeps p cur x = true) ∧ newOpen p cur = true)) := by
  simp only [regimeI] at h
  by_cases hv : (valid p && valid cur) = true
  · have hv' := hv
    simp only [Bool.and_eq_true] at hv'
    refine ⟨valid_wf hv'.1, valid_wf hv'.2, ?_⟩
    by_cases hs : sameItems p cur = true
    · left
      simp only [sameItems, Bool.and_eq_true, List.all_eq_true] at hs
      exact hs
    · by_cases ht : (total p == total cur && p.all (keeps p cur) && newOpen p cur && funded p cur) = true
      · right
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ht
        exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2⟩
      · simp [hv, hs, ht] at h
  · simp [hv] at h

theorem total_eq_of_wt (l l' : List (Item τ)) (h : wf l = true) (h' : wf l' = true)
    (hids : ∀ i, i ∈ ids l ↔ i ∈ ids l') (hwt : ∀ i, wt l i = wt l' i) : total l = total l' := by
  have t1 := sumBy_le_of_nodup (wt l) (ids l') (ids l) (ids_nodup l h)
    (fun j hj hn => absurd ((hids j).1 hj) hn)
  have t2 := sumBy_le_of_nodup (wt l) (ids l) (ids l') (ids_nodup l' h')
    (fun j hj hn => absurd ((hids j).2 hj) hn)
  have t3 := sumBy_congr_mem (f := wt l) (g := wt l') (ids l') (fun i _ => hwt i)
  rw [total_by_id l h, total_by_id l' h']; omega

/-- R1. Under `same` and `refined` the total is unchanged, so two percentages are comparable. -/
theorem regime_total {p cur : List (Item τ)}
    (h : regimeI (some p) cur = .same ∨ regimeI (some p) cur = .refined) : total p = total cur := by
  obtain ⟨hp, hc, hcase⟩ := regime_cases h
  rcases hcase with ⟨h1, h2⟩ | h
  · have hids : ∀ i, i ∈ ids p ↔ i ∈ ids cur := fun i =>
      ⟨fun hi => by
        obtain ⟨x, hx, e⟩ := exists_of_mem_ids hi
        obtain ⟨y, hy, hid, _⟩ := twin_spec (h1 x hx)
        exact e ▸ hid ▸ mem_ids_of_mem hy,
       fun hi => by
        obtain ⟨y, hy, e⟩ := exists_of_mem_ids hi
        obtain ⟨x, hx, hid, _⟩ := twin_spec (h2 y hy)
        exact e ▸ hid ▸ mem_ids_of_mem hx⟩
    refine total_eq_of_wt p cur hp hc hids (fun i => ?_)
    by_cases hi : i ∈ ids p
    · obtain ⟨x, hx, e⟩ := exists_of_mem_ids hi
      obtain ⟨y, hy, hid, _, hw, _⟩ := twin_spec (h1 x hx)
      subst e
      rw [wt_of_mem p hp x hx, ← hid, wt_of_mem cur hc y hy, hw]
    · rw [wt_of_not_mem p i hi, wt_of_not_mem cur i (fun m => hi ((hids i).2 m))]
  · exact h.1

/-- R2. Under `same` and `refined` nothing is dropped: every earlier item is still there, with
no dependency removed and no weight added, and with the same weight if it was earning. -/
theorem regime_keeps {p cur : List (Item τ)}
    (h : regimeI (some p) cur = .same ∨ regimeI (some p) cur = .refined) :
    ∀ x ∈ p, ∃ y ∈ cur, y.id = x.id ∧ (∀ d ∈ x.deps, d ∈ y.deps) ∧ y.weight ≤ x.weight ∧
      (eff p x.id ≠ 0 → y.weight = x.weight) := by
  intro x hx
  rcases (regime_cases h).2.2 with h | h
  · obtain ⟨y, hy, hid, _, hw, hd⟩ := twin_spec (h.1 x hx)
    exact ⟨y, hy, hid, fun d hdm => hd ▸ hdm, Nat.le_of_eq hw, fun _ => hw⟩
  · have hk := h.2.1 x hx
    unfold keeps at hk
    split at hk
    · exact absurd hk (by simp)
    · rename_i y hf
      obtain ⟨hy, hid⟩ := find_some hf
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        beq_iff_eq] at hk
      obtain ⟨hd, hw⟩ := hk
      refine ⟨y, hy, hid, hd, ?_, ?_⟩
      · rcases hw with hw | hw
        · exact Nat.le_of_eq hw
        · exact hw.2
      · intro hne
        rcases hw with hw | hw
        · exact hw
        · exact absurd hw.1 hne

/-- R3. Under `same` and `refined`, every new item has no accepted credit. -/
theorem regime_new_open {p cur : List (Item τ)}
    (h : regimeI (some p) cur = .same ∨ regimeI (some p) cur = .refined) :
    ∀ y ∈ cur, y.id ∉ ids p → cred y = 0 := by
  intro y hy hn
  rcases (regime_cases h).2.2 with h | h
  · obtain ⟨x, hx, hid, _⟩ := twin_spec (h.2 y hy)
    exact absurd (hid ▸ mem_ids_of_mem hx) hn
  · have := h.2.2
    simp only [newOpen, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rcases this y hy with h1 | h1
    · exact absurd h1 hn
    · exact h1

/-- R4, THE PROPERTY `refined` IS FOR. In a `same` or `refined` step in which no earlier item's
accepted credit improved, earned does not rise. So a rise in earned always shows up as a rise in
the accepted credit of an item that already existed. -/
theorem regime_no_gain {p cur : List (Item τ)}
    (h : regimeI (some p) cur = .same ∨ regimeI (some p) cur = .refined)
    (hno : ∀ x ∈ p, ∀ y ∈ cur, y.id = x.id → cred y ≤ cred x) : earned cur ≤ earned p := by
  obtain ⟨hp, hc, _⟩ := regime_cases h
  refine no_gain p cur hp hc (fun x hx => ?_) (regime_new_open h)
  obtain ⟨y, hy, hid, hd, hw, hw'⟩ := regime_keeps h x hx
  exact ⟨y, hy, hid, hd, hno x hx y hy hid, hw, hw'⟩

/-- Weight of the heaviest item that is not at full effective credit: what a reader should see
beside any grade. -/
def largestOpen : List (Item τ) → Nat
  | [] => 0
  | it :: rest => max (if own (eff rest) it < scale then it.weight else 0) (largestOpen rest)

/-! ## 11. The two entry points, in input order -/

inductive Reject
  | zeroWeight | duplicateId | unknownDependency | overflow
deriving Repr, DecidableEq

inductive Verdict
  | unmeasured
  | rejected (why : Reject)
  | scored (earned total : Nat)
deriving Repr, DecidableEq

/-- Why `wf` failed, for the message only. -/
def reason : List (Item τ) → Reject
  | [] => .overflow
  | it :: rest =>
    if it.weight = 0 then .zeroWeight
    else if it.id ∈ ids rest then .duplicateId
    else if !it.deps.all (fun d => decide (d ∈ ids rest)) then .unknownDependency
    else reason rest

/-- Score a ledger given in input order (dependencies first). `earned` is in units of
weight/1000: the percentage is `earned / (total × 1000)`. -/
def score (lines : List (Item τ)) : Verdict :=
  let l := lines.reverse
  if l.isEmpty then .unmeasured
  else if !wf l then .rejected (reason l)
  else if !decide (total l * scale < 2 ^ 64) then .rejected .overflow
  else .scored (earned l) (total l)

def regime (prev : Option (List (Item τ))) (cur : List (Item τ)) : Regime :=
  regimeI (prev.map List.reverse) cur.reverse

/-- A score that is printed is well formed, fits in 64 bits and is at most the total. -/
theorem score_sound {lines : List (Item τ)} {e t : Nat} (h : score lines = .scored e t) :
    wf lines.reverse = true ∧ e = earned lines.reverse ∧ t = total lines.reverse ∧
    e ≤ t * scale ∧ t * scale < 2 ^ 64 := by
  simp only [score] at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · rename_i _ hwf hfit
        simp only [Verdict.scored.injEq] at h
        obtain ⟨h1, h2⟩ := h
        subst h1; subst h2
        exact ⟨by simpa using hwf, rfl, rfl, earned_le _, by simpa using hfit⟩

/-! ## 12. The line format and the report

One item per line: `<id> <hash> <seen> <weight> <credit> <deps>`.

* Lines end with `\n`. An empty line is skipped. There are no comments.
* The six fields are separated by exactly one space. Anything else is `fieldCount`.
* `id`: 1 to 96 characters from `A-Z a-z 0-9 _ . : -`. The id `-` alone is refused, because
  `-` in the last field means "no dependencies".
* `hash`, `seen`: exactly 16 characters from `0-9 a-f`. Upper case is refused, so that two
  spellings of one hash cannot differ.
* `weight`, `credit`: 1 to 20 decimal digits, below 2^64. No sign.
* `credit` above 1000 is refused (`creditRange`). The core function still clamps, for callers
  that build items directly, but a plug-in that prints 1100 has a bug worth hearing about.
* `deps`: `-`, or ids separated by single commas.
* The first failing check names the refusal, in this order: field count, id, hashes, numbers,
  credit range, dependencies. -/

inductive ParseError
  | fieldCount | badId | badHash | badNumber | creditRange
deriving Repr, DecidableEq

def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == ':' || c == '-'

def isHexChar (c : Char) : Bool := c.isDigit || (decide ('a' ≤ c) && decide (c ≤ 'f'))

def validId (cs : List Char) : Bool :=
  decide (1 ≤ cs.length) && decide (cs.length ≤ 96) && cs.all isIdChar && cs != ['-']

def validHash (cs : List Char) : Bool := cs.length == 16 && cs.all isHexChar

def parseNat (cs : List Char) : Option Nat :=
  if cs.isEmpty || decide (20 < cs.length) || !cs.all Char.isDigit then none
  else
    let n := cs.foldl (fun a c => 10 * a + (c.toNat - '0'.toNat)) 0
    if n < 2 ^ 64 then some n else none

def splitOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = sep then [] :: splitOn sep cs
    else match splitOn sep cs with
      | h :: t => (c :: h) :: t
      | [] => [[c]]

def parseDeps (cs : List Char) : Except ParseError (List String) :=
  if cs = ['-'] then .ok []
  else
    let parts := splitOn ',' cs
    if parts.all validId then .ok (parts.map String.ofList) else .error .badId

def parseLine (cs : List Char) : Except ParseError (Item String) :=
  match splitOn ' ' cs with
  | [id, hash, seen, w, c, deps] =>
    if !validId id then .error .badId
    else if !(validHash hash && validHash seen) then .error .badHash
    else match parseNat w, parseNat c with
      | some w, some c =>
        if 1000 < c then .error .creditRange
        else match parseDeps deps with
          | .ok ds => .ok ⟨String.ofList id, String.ofList hash, String.ofList seen, w, c, ds⟩
          | .error e => .error e
      | _, _ => .error .badNumber
  | _ => .error .fieldCount

def parseLines : Nat → List (List Char) → Except (Nat × ParseError) (List (Item String))
  | _, [] => .ok []
  | n, l :: ls =>
    if l.isEmpty then parseLines (n + 1) ls
    else match parseLine l with
      | .error e => .error (n, e)
      | .ok it => match parseLines (n + 1) ls with
        | .error e => .error e
        | .ok its => .ok (it :: its)

/-- Parse a whole ledger. A refusal carries the 1-based line number. -/
def parse (s : String) : Except (Nat × ParseError) (List (Item String)) :=
  parseLines 1 (splitOn '\n' s.toList)

/-- What is printed for one ledger: the score, the regime against the previous ledger, the
weight of the heaviest item that is not full, and the items that gave up weight since the
previous ledger as (id, weight before, weight after), in the previous ledger's order. -/
structure Report (τ : Type) where
  verdict : Verdict
  regime : Regime
  largestOpen : Nat
  donors : List (τ × Nat × Nat)
deriving Repr, DecidableEq

def report (prev : Option (List (Item τ))) (cur : List (Item τ)) : Report τ :=
  let r := regime prev cur
  { verdict := score cur
    regime := r
    largestOpen := match score cur with
      | .scored _ _ => largestOpen cur.reverse
      | _ => 0
    donors := match prev with
      | none => []
      | some p => if r = .unmeasured then [] else (donors p.reverse cur.reverse).reverse }

/-- Text in, report out. A previous ledger that does not parse counts as no previous ledger. -/
def grade (prev : Option String) (cur : String) : Except (Nat × ParseError) (Report String) :=
  match parse cur with
  | .error e => .error e
  | .ok c =>
    .ok (report (match prev with
      | none => none
      | some s => (parse s).toOption) c)

def gradeOk (prev : Option String) (cur : String) : Option (Report String) := (grade prev cur).toOption

def parseError (s : String) : Option (Nat × ParseError) :=
  match parse s with
  | .error e => some e
  | .ok _ => none

/-! ## 13. Counterexamples and test vectors (all checked by `decide`)

`mk id weight credit deps` is an item whose evidence is current. Lists are in input order. -/

def mk (id w c : Nat) (deps : List Nat) : Item Nat := ⟨id, 0, 0, w, c, deps⟩

def scoreG (c : Comb τ) (lines : List (Item τ)) : Nat × Nat := (earnedG c lines.reverse, total lines.reverse)

/-- Question 1, a rule that FAILS: leave blocked items out of the denominator. -/
def totalUnblocked : List (Item τ) → Nat
  | [] => 0
  | it :: rest =>
    (if it.deps.all (fun d => decide (scale ≤ eff rest d)) then it.weight else 0) + totalUnblocked rest

/-- Improving item 1 from 0 to full LOWERS the percentage from 1000/2000 to 2000/11000, because
it brings the blocked item 3 back into the denominator. -/
example :
    let before := [mk 1 1 0 [], mk 2 1 1000 [], mk 3 9 0 [1]].reverse
    let after := [mk 1 1 1000 [], mk 2 1 1000 [], mk 3 9 0 [1]].reverse
    improves before after = true ∧
    (earned before, totalUnblocked before) = (1000, 2) ∧
    (earned after, totalUnblocked after) = (2000, 11) := by decide

/-- Question 1, all-or-nothing: lawful, but a dependency at 0.999 wipes out a full item of
weight 100000. The minimum rule gives it 0.999. -/
example :
    scoreG ownGate [mk 1 1000 999 [], mk 2 100000 1000 [1]] = (999000, 101000) ∧
    scoreG own [mk 1 1000 999 [], mk 2 100000 1000 [1]] = (100899000, 101000) := by decide

/-- Questions 1 and 4, product: lawful, but a shared dependency is charged once per path. Item τ 1
is at 0.5 and items 2, 3, 4 are full; 4 depends on 2 and 3, which both depend on 1. The product
gives item 4 a credit of 0.25, the minimum gives 0.5. -/
example :
    let d := [mk 1 1000 500 [], mk 2 1000 1000 [1], mk 3 1000 1000 [1], mk 4 1000 1000 [2, 3]]
    effG ownProd d.reverse 4 = 250 ∧ effG own d.reverse 4 = 500 ∧ effG own d.reverse 1 = 500 := by
  decide

/-- Question 4: the shared item's weight is counted once. Closing it adds exactly its own
weight and unblocks the three items above it. -/
example :
    score [mk 1 1000 0 [], mk 2 1000 1000 [1], mk 3 1000 1000 [1], mk 4 1000 1000 [2, 3]]
      = .scored 0 4000 ∧
    score [mk 1 1000 1000 [], mk 2 1000 1000 [1], mk 3 1000 1000 [1], mk 4 1000 1000 [2, 3]]
      = .scored 4000000 4000 := by decide

/-- Question 2: a closed item whose content changed (hash 7 to 8, evidence still for 7). The
plug-in still reports full credit; the core accepts none, and the item above it earns nothing.
The label is `refined`. After the evidence is re-run the credit is back and the label is `same`. -/
example :
    let before := [⟨1, 7, 7, 1000, 1000, []⟩, mk 2 1000 1000 [1]]
    let changed := [⟨1, 8, 7, 1000, 1000, []⟩, mk 2 1000 1000 [1]]
    let rerun := [⟨1, 8, 8, 1000, 1000, []⟩, mk 2 1000 1000 [1]]
    score before = .scored 2000000 2000 ∧ score changed = .scored 0 2000 ∧
    regime (some before) changed = .refined ∧
    score rerun = .scored 2000000 2000 ∧ regime (some changed) rerun = .same := by decide

/-- Question 3: 10 units in 3 parts. Rounding each share down loses 1; rounding up gains 2. -/
example : shares 10 3 = [3, 3, 4] ∧ sum (shares 10 3) = 10 ∧ 3 * (10 / 3) = 9 ∧ 3 * ((10 + 2) / 3) = 12 := by
  decide

/-- A split: item 2 (open, 1000) keeps 334 and gains two open pieces. Nothing changes. -/
example :
    let before := [mk 1 1000 1000 [], mk 2 1000 0 [1]]
    let after := [mk 1 1000 1000 [], mk 3 333 0 [], mk 4 333 0 [1], mk 2 334 0 [1, 3, 4]]
    score before = .scored 1000000 2000 ∧ score after = .scored 1000000 2000 ∧
    regime (some before) after = .refined := by decide

/-- Question 5: dropping the failing item raises 1 of 2 to 1 of 1. It is `replanned`. -/
example :
    score [mk 1 1000 1000 [], mk 2 1000 0 []] = .scored 1000000 2000 ∧
    score [mk 1 1000 1000 []] = .scored 1000000 1000 ∧
    regime (some [mk 1 1000 1000 [], mk 2 1000 0 []]) [mk 1 1000 1000 []] = .replanned := by decide

/-- Question 5: dropping an item and giving its weight to a new, closed one keeps the total and
is still `replanned`. -/
example : regime (some [mk 1 1000 1000 [], mk 2 1000 0 []]) [mk 1 1000 1000 [], mk 3 1000 1000 []]
    = .replanned := by decide

/-- Moving weight between two open items (towards the easy one) is `replanned`. -/
example : regime (some [mk 1 900 0 [], mk 2 100 0 []]) [mk 1 100 0 [], mk 2 900 0 []] = .replanned := by
  decide

/-- Removing a dependency from a blocked item would let it earn; it is `replanned`. -/
example :
    score [mk 1 1000 0 [], mk 2 1000 1000 [1]] = .scored 0 2000 ∧
    score [mk 1 1000 0 [], mk 2 1000 1000 []] = .scored 1000000 2000 ∧
    regime (some [mk 1 1000 0 [], mk 2 1000 1000 [1]]) [mk 1 1000 0 [], mk 2 1000 1000 []]
      = .replanned := by decide

/-- Taking weight from an item that is earning is `replanned`, even with the total kept. -/
example : regime (some [mk 1 1000 1000 []]) [mk 1 500 1000 [], mk 2 500 0 []] = .replanned := by decide

/-- REGRESSION (coordinator, 2026-12-20). A hard open item hands 999 of its 1000 to a new item
that arrives closed: 0 % becomes 99.9 %. This was `refined`; it must be `replanned`. -/
example :
    score [mk 1 1000 0 []] = .scored 0 1000 ∧
    score [mk 2 999 1000 [], mk 1 1 0 [2]] = .scored 999000 1000 ∧
    regime (some [mk 1 1000 0 []]) [mk 2 999 1000 [], mk 1 1 0 [2]] = .replanned := by decide

/-- REGRESSION. The same with a new item that the donor does not depend on, closed or open. -/
example :
    regime (some [mk 1 1000 0 []]) [mk 2 999 1000 [], mk 1 1 0 []] = .replanned ∧
    regime (some [mk 1 1000 0 []]) [mk 2 999 0 [], mk 1 1 0 []] = .replanned := by decide

/-- Budget per parent, several donors. Items 1 and 2 give up 500 each to a shared new item 3:
`refined`. Item τ 1 gives up 999 and item 2 gives up 1, and the new item is below 2 only:
`replanned`, because 1 gave up weight that did not land below it. -/
example :
    regime (some [mk 1 1000 0 [], mk 2 1000 0 []]) [mk 3 1000 0 [], mk 1 500 0 [3], mk 2 500 0 [3]]
      = .refined ∧
    regime (some [mk 1 1000 0 [], mk 2 1000 0 []]) [mk 3 1000 0 [], mk 1 1 0 [], mk 2 999 0 [3]]
      = .replanned := by decide

/-- Nested split in one step: 1 keeps 300, new 2 below it holds 300, new 3 below 2 holds 300. -/
example : regime (some [mk 1 900 0 []]) [mk 3 300 0 [], mk 2 300 0 [3], mk 1 300 0 [2]] = .refined := by
  decide

/-- THE TWO-STEP VERSION, WHICH REMAINS POSSIBLE. Step 1 splits with the new item open: `refined`,
score unchanged. Step 2 closes the new item: `same`, and the score is 99.9 %. The core cannot
tell that item 2 was trivial. What it can show: the split gave away 999 of 1000 (`donors`), and
the heaviest open item now weighs 1 of 1000 (`largestOpen`). -/
example :
    let s0 := [mk 1 1000 0 []]
    let s1 := [mk 2 999 0 [], mk 1 1 0 [2]]
    let s2 := [mk 2 999 1000 [], mk 1 1 0 [2]]
    regime (some s0) s1 = .refined ∧ score s1 = .scored 0 1000 ∧
    donors s0.reverse s1.reverse = [(1, 1000, 1)] ∧
    regime (some s1) s2 = .same ∧ score s2 = .scored 999000 1000 ∧
    largestOpen s1.reverse = 999 ∧ largestOpen s2.reverse = 1 := by decide

/-- A reordered ledger has the same score (`order_independent`) and is `same` (`regime_reorder`). -/
example :
    score [mk 1 1000 1000 [], mk 2 500 0 []] = score [mk 2 500 0 [], mk 1 1000 1000 []] ∧
    regime (some [mk 1 1000 1000 [], mk 2 500 0 []]) [mk 2 500 0 [], mk 1 1000 1000 []] = .same := by
  decide

/-- Strict input. -/
example : score ([] : List (Item Nat)) = .unmeasured := by decide
example : score [mk 1 1 1000 [], mk 1 1 0 []] = .rejected .duplicateId := by decide
example : score [mk 1 0 1000 []] = .rejected .zeroWeight := by decide
example : score [mk 1 1 1000 [2]] = .rejected .unknownDependency := by decide
example : score [mk 1 1 1000 [1]] = .rejected .unknownDependency := by decide
example : score [mk 2 1 1000 [1], mk 1 1 1000 []] = .rejected .unknownDependency := by decide
example : score [mk 1 18446744073709552 1000 []] = .rejected .overflow := by decide
example : score [mk 1 18446744073709551 1000 []] = .scored 18446744073709551000 18446744073709551 := by
  decide
example : regime none [mk 1 1 1000 []] = .unmeasured := by decide
example : regime (some []) [mk 1 1 1000 []] = .unmeasured := by decide
example : regime (some [mk 1 1 0 []]) [mk 1 1 1000 []] = .same := by decide

/-- Clamping, partial credit and a chain: credit 1500 counts as 1000; item 3 is held at 0.4 by
item 2. -/
example : score [mk 1 1500 1500 [], mk 2 2000 400 [1], mk 3 500 1000 [2]] = .scored 2500000 4000 := by
  decide

/-! ## 14. Vectors in the line format

Checked by evaluation (`#guard`), not by the kernel: a wrong expected value fails the file, but
these are tests, not theorems. `ln id weight credit deps` is a line with both hashes
`0000000000000000`; `lh` takes the two hashes as well. -/

def Z : String := "0000000000000000"
def ln (id : String) (w c : Nat) (deps : String) : String := s!"{id} {Z} {Z} {w} {c} {deps}\n"
def lh (id hash seen : String) (w c : Nat) (deps : String) : String := s!"{id} {hash} {seen} {w} {c} {deps}\n"
def out (v : Verdict) (r : Regime) (open_ : Nat) (d : List (String × Nat × Nat)) : Option (Report String) :=
  some ⟨v, r, open_, d⟩

-- Strict input (no previous ledger, so the regime is `unmeasured`).
#guard gradeOk none "" = out .unmeasured .unmeasured 0 []
#guard gradeOk none "\n\n" = out .unmeasured .unmeasured 0 []
#guard gradeOk none (ln "a" 1 1000 "-" ++ ln "a" 1 0 "-") = out (.rejected .duplicateId) .unmeasured 0 []
#guard gradeOk none (ln "a" 0 1000 "-") = out (.rejected .zeroWeight) .unmeasured 0 []
#guard gradeOk none (ln "a" 1 1000 "b") = out (.rejected .unknownDependency) .unmeasured 0 []
#guard gradeOk none (ln "a" 1 1000 "a") = out (.rejected .unknownDependency) .unmeasured 0 []
#guard gradeOk none (ln "b" 1 1000 "a" ++ ln "a" 1 1000 "-") = out (.rejected .unknownDependency) .unmeasured 0 []
#guard gradeOk none (ln "a" 18446744073709552 1000 "-") = out (.rejected .overflow) .unmeasured 0 []
#guard gradeOk none (ln "a" 18446744073709551 1000 "-")
  = out (.scored 18446744073709551000 18446744073709551) .unmeasured 0 []

-- Scores.
#guard gradeOk none (ln "podman-orchestration.R3" 1500 1000 "-") = out (.scored 1500000 1500) .unmeasured 0 []
#guard gradeOk none (ln "a" 1500 1000 "-" ++ ln "b" 2000 400 "a" ++ ln "c" 500 1000 "b")
  = out (.scored 2500000 4000) .unmeasured 2000 []
#guard gradeOk none (ln "d" 1000 0 "-" ++ ln "b" 1000 1000 "d" ++ ln "c" 1000 1000 "d" ++ ln "a" 1000 1000 "b,c")
  = out (.scored 0 4000) .unmeasured 1000 []
#guard gradeOk none (ln "d" 1000 1000 "-" ++ ln "b" 1000 1000 "d" ++ ln "c" 1000 1000 "d" ++ ln "a" 1000 1000 "b,c")
  = out (.scored 4000000 4000) .unmeasured 0 []
#guard gradeOk none (ln "a" 1000 1000 "-" ++ "\n" ++ ln "b" 1000 0 "a") = out (.scored 1000000 2000) .unmeasured 1000 []

-- A changed content hash: the credit is gone until the evidence is re-run.
def h7 : String := "0000000000000007"
def h8 : String := "00000000000000a8"
def before : String := lh "lemma" h7 h7 1000 1000 "-" ++ ln "thm" 1000 1000 "lemma"
def changed : String := lh "lemma" h8 h7 1000 1000 "-" ++ ln "thm" 1000 1000 "lemma"
def rerun : String := lh "lemma" h8 h8 1000 1000 "-" ++ ln "thm" 1000 1000 "lemma"
#guard gradeOk none before = out (.scored 2000000 2000) .unmeasured 0 []
#guard gradeOk (some before) changed = out (.scored 0 2000) .refined 1000 []
#guard gradeOk (some changed) rerun = out (.scored 2000000 2000) .same 0 []

-- `same`: credit changed; and a pure reordering.
#guard gradeOk (some (ln "a" 1 0 "-")) (ln "a" 1 1000 "-") = out (.scored 1000 1) .same 0 []
#guard gradeOk (some (ln "a" 1000 1000 "-" ++ ln "b" 500 0 "-")) (ln "b" 500 0 "-" ++ ln "a" 1000 1000 "-")
  = out (.scored 1000000 1500) .same 500 []
#guard gradeOk (some (ln "a" 1000 1000 "-" ++ ln "b" 500 0 "-" ++ ln "c" 500 0 "a,b"))
    (ln "b" 500 0 "-" ++ ln "a" 1000 1000 "-" ++ ln "c" 500 0 "a,b")
  = out (.scored 1000000 2000) .same 500 []

-- `refined`: a split, several donors with a shared piece, a nested split.
#guard gradeOk (some (ln "a" 1000 1000 "-" ++ ln "b" 1000 0 "a"))
    (ln "a" 1000 1000 "-" ++ ln "c" 333 0 "-" ++ ln "d" 333 0 "a" ++ ln "b" 334 0 "a,c,d")
  = out (.scored 1000000 2000) .refined 334 [("b", 1000, 334)]
#guard gradeOk (some (ln "a" 1000 0 "-" ++ ln "b" 1000 0 "-"))
    (ln "c" 1000 0 "-" ++ ln "a" 500 0 "c" ++ ln "b" 500 0 "c")
  = out (.scored 0 2000) .refined 1000 [("a", 1000, 500), ("b", 1000, 500)]
#guard gradeOk (some (ln "a" 900 0 "-")) (ln "c" 300 0 "-" ++ ln "b" 300 0 "c" ++ ln "a" 300 0 "b")
  = out (.scored 0 900) .refined 300 [("a", 900, 300)]

-- REGRESSION: weight handed to a new item that arrives closed, or that the donor does not depend on.
#guard gradeOk (some (ln "hard" 1000 0 "-")) (ln "easy" 999 1000 "-" ++ ln "hard" 1 0 "easy")
  = out (.scored 999000 1000) .replanned 1 [("hard", 1000, 1)]
#guard gradeOk (some (ln "hard" 1000 0 "-")) (ln "easy" 999 1000 "-" ++ ln "hard" 1 0 "-")
  = out (.scored 999000 1000) .replanned 1 [("hard", 1000, 1)]
#guard gradeOk (some (ln "hard" 1000 0 "-")) (ln "easy" 999 0 "-" ++ ln "hard" 1 0 "-")
  = out (.scored 0 1000) .replanned 999 [("hard", 1000, 1)]

-- The two-step version, which remains possible: `donors` in step 1 is the tell.
#guard gradeOk (some (ln "hard" 1000 0 "-")) (ln "easy" 999 0 "-" ++ ln "hard" 1 0 "easy")
  = out (.scored 0 1000) .refined 999 [("hard", 1000, 1)]
#guard gradeOk (some (ln "easy" 999 0 "-" ++ ln "hard" 1 0 "easy")) (ln "easy" 999 1000 "-" ++ ln "hard" 1 0 "easy")
  = out (.scored 999000 1000) .same 1 []

-- Other `replanned` steps. A dropped item is listed as a donor that kept 0.
#guard gradeOk (some (ln "a" 1000 0 "-" ++ ln "b" 1000 0 "-")) (ln "c" 1000 0 "-" ++ ln "a" 1 0 "-" ++ ln "b" 999 0 "c")
  = out (.scored 0 2000) .replanned 1000 [("a", 1000, 1), ("b", 1000, 999)]
#guard gradeOk (some (ln "a" 1000 1000 "-" ++ ln "b" 1000 0 "-")) (ln "a" 1000 1000 "-")
  = out (.scored 1000000 1000) .replanned 0 [("b", 1000, 0)]
#guard gradeOk (some (ln "a" 1000 1000 "-" ++ ln "b" 1000 0 "-")) (ln "a" 1000 1000 "-" ++ ln "c" 1000 1000 "-")
  = out (.scored 2000000 2000) .replanned 0 [("b", 1000, 0)]
#guard gradeOk (some (ln "a" 900 0 "-" ++ ln "b" 100 0 "-")) (ln "a" 100 0 "-" ++ ln "b" 900 0 "-")
  = out (.scored 0 1000) .replanned 900 [("a", 900, 100)]
#guard gradeOk (some (ln "a" 1000 0 "-" ++ ln "b" 1000 1000 "a")) (ln "a" 1000 0 "-" ++ ln "b" 1000 1000 "-")
  = out (.scored 1000000 2000) .replanned 1000 []
#guard gradeOk (some (ln "a" 1000 1000 "-")) (ln "a" 500 1000 "-" ++ ln "b" 500 0 "-")
  = out (.scored 500000 1000) .replanned 500 [("a", 1000, 500)]

-- `unmeasured`: no previous ledger, an empty one, one that is refused, one that does not parse.
#guard gradeOk (some "") (ln "a" 1 1000 "-") = out (.scored 1000 1) .unmeasured 0 []
#guard gradeOk (some (ln "a" 0 1000 "-")) (ln "a" 1 1000 "-") = out (.scored 1000 1) .unmeasured 0 []
#guard gradeOk (some "garbage\n") (ln "a" 1 1000 "-") = out (.scored 1000 1) .unmeasured 0 []

-- Parse refusals, with the line number.
#guard parseError (ln "a" 1 1000 "-") = none
#guard parseError s!"a {Z} {Z} 1 1000\n" = some (1, .fieldCount)
#guard parseError s!"a {Z} {Z} 1 1000 - x\n" = some (1, .fieldCount)
#guard parseError s!"a {Z} {Z}  1 1000 -\n" = some (1, .fieldCount)
#guard parseError s!" a {Z} {Z} 1 1000 -\n" = some (1, .fieldCount)
#guard parseError s!"a {Z} {Z} 1 1000 - \n" = some (1, .fieldCount)
#guard parseError s!"a\t{Z} {Z} 1 1000 -\n" = some (1, .fieldCount)
#guard parseError s!"# a comment\n" = some (1, .fieldCount)
#guard parseError (ln "a" 1 1000 "-" ++ "\n" ++ s!"b {Z} 1 1000 -\n") = some (3, .fieldCount)
#guard parseError (ln "a/b" 1 1000 "-") = some (1, .badId)
#guard parseError (ln "é" 1 1000 "-") = some (1, .badId)
#guard parseError (ln "-" 1 1000 "-") = some (1, .badId)
#guard parseError (ln (String.ofList (List.replicate 96 'a')) 1 1000 "-") = none
#guard parseError (ln (String.ofList (List.replicate 97 'a')) 1 1000 "-") = some (1, .badId)
#guard parseError (ln "a" 1 1000 "b,") = some (1, .badId)
#guard parseError (ln "a" 1 1000 "b,,c") = some (1, .badId)
#guard parseError (ln "a" 1 1000 "b c") = some (1, .fieldCount)
#guard parseError s!"a {Z} {Z} 1 1000 -\r\n" = some (1, .badId)
#guard parseError (lh "a" "000000000000000" Z 1 1000 "-") = some (1, .badHash)
#guard parseError (lh "a" Z "00000000000000000" 1 1000 "-") = some (1, .badHash)
#guard parseError (lh "a" "00000000000000AB" Z 1 1000 "-") = some (1, .badHash)
#guard parseError (lh "a" "000000000000000g" Z 1 1000 "-") = some (1, .badHash)
#guard parseError (lh "a/b" "xyz" Z 1 1000 "-") = some (1, .badId)
#guard parseError s!"a {Z} {Z} +1 1000 -\n" = some (1, .badNumber)
#guard parseError s!"a {Z} {Z} -1 1000 -\n" = some (1, .badNumber)
#guard parseError s!"a {Z} {Z} 1.5 1000 -\n" = some (1, .badNumber)
#guard parseError s!"a {Z} {Z} 1 0x10 -\n" = some (1, .badNumber)
#guard parseError s!"a {Z} {Z} 18446744073709551616 1000 -\n" = some (1, .badNumber)
#guard parseError s!"a {Z} {Z} 18446744073709551615 1000 -\n" = none
#guard parseError s!"a {Z} {Z} 007 1000 -\n" = none
#guard parseError (ln "a" 1 1001 "-") = some (1, .creditRange)
#guard parseError (ln "a" 1 1000 "-" ++ ln "b" 1 1500 "a") = some (2, .creditRange)

end Ledger

#print axioms Ledger.lawful_own
#print axioms Ledger.lawful_ownGate
#print axioms Ledger.lawful_ownProd
#print axioms Ledger.earnedG_mono
#print axioms Ledger.earned_le
#print axioms Ledger.earned_mono
#print axioms Ledger.add_unearned_not_higher
#print axioms Ledger.split_invariant
#print axioms Ledger.shares_sum
#print axioms Ledger.shares_pos
#print axioms Ledger.full_iff
#print axioms Ledger.no_credit_survives
#print axioms Ledger.blocked_by_dep
#print axioms Ledger.flat_sum
#print axioms Ledger.flat_agrees
#print axioms Ledger.regime_total
#print axioms Ledger.regime_keeps
#print axioms Ledger.score_sound
#print axioms Ledger.eff_fix
#print axioms Ledger.no_gain
#print axioms Ledger.order_independent
#print axioms Ledger.regime_new_open
#print axioms Ledger.regime_no_gain
#print axioms Ledger.regime_same_of_keys
#print axioms Ledger.regime_reorder
