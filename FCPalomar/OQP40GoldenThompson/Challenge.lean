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
# Challenge: Open Quantum Problem 40, the Golden–Thompson inequality

Copied verbatim from Formal Conjectures (The Formal Conjectures Authors, Apache-2.0) at commit
`97bccba6192ebfe4e2f3ec4049914cd8e43c71f0` of branch `pr/OQP40RefinedBMV` in
VictorLiwentao/formal-conjectures (google-deepmind/formal-conjectures pull request 9355):
`FormalConjectures/OpenQuantumProblems/40.lean` (`refined_bmv.variants.golden_thompson`).
The statement uses no definitions of that file. Only imports, attributes, test lemmas and
unrelated declarations are left out.
The `sorry` marks the statement to be proved; it is not a proof.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem40

/--
The case $n = m = 1$ of the lower bound is the Golden–Thompson inequality
$\operatorname{tr} \exp(\log A + \log B) \le \operatorname{tr}(AB)$ [Go65, Th65].
-/
theorem refined_bmv.variants.golden_thompson :
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ), A.PosDef → B.PosDef →
      (cfc Real.exp (cfc Real.log A + cfc Real.log B)).trace.re ≤ (A * B).trace.re := by
  sorry

end OpenQuantumProblem40

end
