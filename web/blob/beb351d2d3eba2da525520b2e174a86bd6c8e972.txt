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
# Definitions for Erdős Problem 1084

Trusted: this file's hash is in `lean/statements.lock`.

Copied from google-deepmind/formal-conjectures at commit
`e688457d92e4b8e29c5b1d9929df72c01d00191a`, with the module-system keywords removed:

- `unitDistNum` from `FormalConjecturesForMathlib/Geometry/Metric.lean`
- `Metric.IsSeparated'` from `FormalConjecturesForMathlib/Topology/MetricSpace/MetricSeparated.lean`
- the notation `ℝ^` from `FormalConjecturesForMathlib/Geometry/Euclidean.lean`
- `Erdos1084.f` from `FormalConjectures/ErdosProblems/1084.lean`
-/

open scoped Finset ENNReal

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart.
-/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

/-- A set `s` is `≥ ε`-separated if its elements are pairwise at distance greater or equal to
`ε` from each other. -/
def Metric.IsSeparated' {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0∞) (s : Set X) : Prop :=
  s.Pairwise (ε ≤ edist · ·)

@[inherit_doc] scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

namespace Erdos1084

open Metric
open scoped EuclideanGeometry

/-- The maximal number of pairs of points which are distance 1 apart that a set of `n` 1-separated
points in `ℝ^d` make. -/
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (ℝ^ d)) (_ : s.card = n) (_ : IsSeparated' 1 (s : Set (ℝ^ d))), unitDistNum s

end Erdos1084
