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
# Challenge: Open Quantum Problem 15, the Gurvits–Barnum purity criterion

Copied verbatim from Formal Conjectures (The Formal Conjectures Authors, Apache-2.0) at commit
`c1c2f91358bcbd3526874b9ce4d0fb0f9d3959bd` of branch `pr/OQP15SeparabilityFromSpectrum` in
VictorLiwentao/formal-conjectures (google-deepmind/formal-conjectures pull request 9354):
`FormalConjectures/OpenQuantumProblems/15.lean` (`IsDensityMatrix`, `IsSeparable`,
`IsAbsolutelySeparable`, `separability_from_spectrum.variants.purity`).
Only imports, attributes, API lemmas and unrelated declarations are left out.
The `sorry` marks the statement to be proved; it is not a proof.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem15

variable {n m : Type*} [Fintype n] [Fintype m]

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A state on $\mathbb{C}^n \otimes \mathbb{C}^m$ is separable if it is a convex combination
$\sum_i p_i\, \alpha_i \otimes \beta_i$ of products of density matrices. By Carathéodory's theorem,
finite sums suffice. -/
def IsSeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (α : Fin r → Matrix n n ℂ) (β : Fin r → Matrix m m ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (α i)) ∧
      (∀ i, IsDensityMatrix (β i)) ∧ ρ = ∑ i, p i • (α i ⊗ₖ β i)

variable [DecidableEq n] [DecidableEq m]

/-- A state $\rho$ is absolutely separable (separable from spectrum) if $U \rho U^\dagger$ is
separable for every unitary $U$. -/
def IsAbsolutelySeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsSeparable (U * ρ * star U)

/--
Gurvits and Barnum [GB02, Corollary 3]: a state on $\mathbb{C}^N \otimes \mathbb{C}^M$ with purity
$\operatorname{tr} \rho^2 \le 1/(NM - 1)$ is separable. The purity is unitarily invariant, so such a
state is absolutely separable.
-/
theorem separability_from_spectrum.variants.purity (N M : ℕ)
    (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) (hρ : IsDensityMatrix ρ)
    (h : (ρ * ρ).trace.re ≤ 1 / ((N : ℝ) * M - 1)) : IsAbsolutelySeparable ρ := by
  sorry

end OpenQuantumProblem15

end
