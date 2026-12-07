/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Wentao Li.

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
module

public import Mathlib

/-!
# Challenge: Ben Green's Open Problem 77, the almost $n^{-2}$ Heilbronn bound

Copied verbatim from Formal Conjectures (The Formal Conjectures Authors, Apache-2.0) at commit
`bcde4d37835ce2039fc811b2704195b10c6aa8c9` of branch `pr/HeilbronnPowerImprovement` in
VictorLiwentao/formal-conjectures (google-deepmind/formal-conjectures pull request 9396):
`FormalConjectures/GreensOpenProblems/77.lean` (`green_77`),
`FormalConjectures/ErdosProblems/507.lean` (`minTriangleArea`, `α`),
`FormalConjecturesForMathlib/Geometry/2d.lean` (`ℝ²`, the orientation and dimension instances,
`triangle_area`) and `FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean` (`≪`).
Only imports, attributes, API lemmas and unrelated declarations are left out.
The `sorry` marks the statement to be proved; it is not a proof.
-/

@[expose] public section

notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry Finset

/-- Oriented angles make sense in 2d.

Note: this can't blindly be added to mathlib as it creates an "instance diamond"
with an instance for modules satisfying `is_empty`. -/
noncomputable instance Module.orientedEuclideanSpaceFinTwo : Module.Oriented ℝ ℝ² (Fin 2) :=
  ⟨Basis.orientation <| PiLp.basisFun 2 _ _⟩

/-- Two dimensional euclidean space is two-dimensional. -/
instance fact_finrank_euclideanSpace_fin_two : Fact (Module.finrank ℝ ℝ² = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace EuclideanGeometry

variable {V P : Type*} {n : ℕ}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

variable [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] {p : Fin n → P}

noncomputable def triangle_area (a b c : P) : ℝ :=
  positiveOrientation.areaForm (a -ᵥ c) (b -ᵥ c) / 2

end EuclideanGeometry

open Asymptotics Filter Topology
open scoped EuclideanGeometry

namespace Erdos507

/--
The minimum (unsigned) area of a triangle determined by three distinct points in a set `S`.
Collinear triples count with area `0`. `EuclideanGeometry.triangle_area` is a signed area, so the
absolute value is taken before the infimum.
-/
noncomputable def minTriangleArea (S : Finset ℝ²) : ℝ :=
  sInf {abs (EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)) |
    (p : Fin 3 → ℝ²) (_ : Function.Injective p) (_ : ∀ i, p i ∈ S)}

/--
$\alpha(n)$ is the supremum of `minTriangleArea S` over all sets `S` of $n$ points in the unit disk.
-/
noncomputable def α (n : ℕ) : ℝ :=
  sSup (minTriangleArea '' { S : Finset ℝ² |
    S.card = n ∧ ↑S ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (S : Set ℝ²) })

end Erdos507

open Erdos507 Filter Topology

namespace Green77

/--
Given $n$ points in the unit disc, must there be a triangle of area at most $n^{-2+o(1)}$
determined by them?

No. OpenAI [OAI26] gives a Lean proof that there are $\eta > 0$ and an unbounded sequence of
sizes $n$ for which some $n$ points in the unit square determine only triangles of area at least
$n^{-2+\eta}$. A translate of the unit square lies in the unit disc, so
$\alpha(n) \ge n^{-2+\eta}$ for these $n$. [OAI26, Theorem 1.1] states the bound for all large
$n$ (`Erdos507.erdos_507.variants.lower_power`).
-/
theorem green_77 :
    ¬ ∃ (o : ℕ → ℝ), Tendsto o atTop (𝓝 0) ∧
      α ≪ fun n ↦ n ^ (-2 + o n) := by
  sorry

end Green77

end
