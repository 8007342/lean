/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

/-!
# Definitions for Erdős Problem 269

Trusted: this file's hash is in `lean/statements.lock`. Copied from google-deepmind/formal-conjectures,
`FormalConjectures/ErdosProblems/269.lean` at commit
`e688457d92e4b8e29c5b1d9929df72c01d00191a`.
-/

namespace Erdos269

/-- A positive integer $n$ has all its prime factors in the set $P$.
By convention, $1$ satisfies this for any $P$ as it has no prime divisors. -/
def HasPrimeFactorsIn (P : Set ℕ) (n : ℕ) : Prop :=
  n > 0 ∧ ∀ p, p.Prime → p ∣ n → p ∈ P

/-- The infinite, strictly increasing sequence $\{a_0, a_1, \dots\}$ of integers
whose prime factors all belong to $P$. -/
noncomputable def a (P : Set ℕ) : ℕ → ℕ := Nat.nth <| HasPrimeFactorsIn P

/-- The $n$-th partial least common multiple, $[a_0, \dots, a_{n-1}]$, which is
the LCM of the first $n$ integers in the sequence. -/
noncomputable def partialLcm (P : Set ℕ) (n : ℕ) : ℕ :=
  (Finset.range n).lcm (a P)

/-- The sum $\sum_{n=1}^\infty \frac{1}{[a_0,\ldots,a_{n - 1}]}$. -/
noncomputable def series (P : Set ℕ) : ℝ := ∑' n, (1 : ℝ) / (partialLcm P n)

end Erdos269
