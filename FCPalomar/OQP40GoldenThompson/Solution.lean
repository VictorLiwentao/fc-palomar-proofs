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
public import FCPalomar.OQP40GoldenThompson.Atlas.LinearAlgebra.Matrix.GoldenThompsonInequality

/-!
# Open Quantum Problem 40: the Golden–Thompson inequality

This file proves `OpenQuantumProblem40.refined_bmv.variants.golden_thompson`: for positive
definite complex matrices $A, B$,
$\operatorname{tr} \exp(\log A + \log B) \le \operatorname{tr}(AB)$, where $\exp$ and $\log$ are
taken by the continuous functional calculus.

The inequality is due to S. Golden (*Lower bounds for the Helmholtz function*, Phys. Rev. 137
(1965) B1127) and C. J. Thompson (*Inequality with applications in statistical mechanics*,
J. Math. Phys. 6 (1965) 1812). Its Lean proof is from facebookresearch/atlas-lean, vendored under
`FCPalomar/OQP40GoldenThompson/Atlas/` with its import closure. That library proves
`MathlibExt.LinearAlgebra.Matrix.GoldenThompsonWanted.golden_thompson`:
$\operatorname{tr} e^{H + K} \le \operatorname{tr}(e^H e^K)$ in the partial order of $\mathbb{C}$
for Hermitian $H, K$, where $e^X$ is the power series `NormedSpace.exp`.

This file adds the bridge (namespace `OpenQuantumProblem40.Bridge`). With the operator norm on
matrices, `CFC.real_exp_eq_normedSpace_exp` identifies `cfc Real.exp X` with `NormedSpace.exp X`
for Hermitian $X$, and `CFC.exp_log` gives `NormedSpace.exp (cfc Real.log A) = A` for positive
definite $A$. Apply the vendored inequality to $H = \log A$ and $K = \log B$ and take real parts.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem40

namespace Bridge

open scoped Matrix.Norms.L2Operator MatrixOrder

variable {d : ℕ}

/-- For Hermitian $X$, the exponential by the continuous functional calculus is the power series
exponential. -/
theorem cfc_exp_eq_exp {X : Matrix (Fin d) (Fin d) ℂ} (hX : IsSelfAdjoint X) :
    cfc Real.exp X = NormedSpace.exp X :=
  CFC.real_exp_eq_normedSpace_exp hX

/-- For positive definite $A$, the power series exponential of `cfc Real.log A` is $A$. -/
theorem exp_cfc_log {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    NormedSpace.exp (cfc Real.log A) = A :=
  CFC.exp_log A hA.isStrictlyPositive

end Bridge

/--
The case $n = m = 1$ of the lower bound is the Golden–Thompson inequality
$\operatorname{tr} \exp(\log A + \log B) \le \operatorname{tr}(AB)$ [Go65, Th65].
-/
theorem refined_bmv.variants.golden_thompson :
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ), A.PosDef → B.PosDef →
      (cfc Real.exp (cfc Real.log A + cfc Real.log B)).trace.re ≤ (A * B).trace.re := by
  intro d A B hA hB
  have hH : IsSelfAdjoint (cfc Real.log A) := cfc_predicate _ _
  have hK : IsSelfAdjoint (cfc Real.log B) := cfc_predicate _ _
  have h := MathlibExt.LinearAlgebra.Matrix.GoldenThompsonWanted.golden_thompson
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr hH) (Matrix.isHermitian_iff_isSelfAdjoint.mpr hK)
  rw [Bridge.exp_cfc_log hA, Bridge.exp_cfc_log hB, ← Bridge.cfc_exp_eq_exp (hH.add hK)] at h
  exact (Complex.le_def.mp h).1

end OpenQuantumProblem40

end
