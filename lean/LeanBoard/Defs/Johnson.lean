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
# The Johnson graph

Trusted: this file's hash is in `lean/statements.lock`. Copied from google-deepmind/formal-conjectures,
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Johnson.lean` at commit
`e688457d92e4b8e29c5b1d9929df72c01d00191a`.
-/

open Finset

namespace SimpleGraph

/-- The Johnson graph $J(n, k)$ has as vertices the $k$-subsets of an $n$-set.
Two vertices are adjacent if their intersection has size $k - 1$. -/
def johnson (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // #s = k} where
  Adj s t := #(s.val ∩ t.val) + 1 = k
  symm.symm s t h := by simpa [inter_comm]
  loopless.irrefl := by simp +contextual

@[inherit_doc] scoped notation "J(" n ", " k ")" => johnson n k

end SimpleGraph
