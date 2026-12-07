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
# Challenge: Open Quantum Problem 40, the upper bound fails (Cha and Lee)

Written for Formal Conjectures, not copied from an existing formalization. The same declarations
are proposed in `FormalConjectures/OpenQuantumProblems/40.lean` by the pull request
google-deepmind/formal-conjectures#9355 (commit `97bccba6192ebfe4e2f3ec4049914cd8e43c71f0` on top of
`e1528c85e79cbeb98f16943eeef9079c068c79e7`), which will link this entry. Only that file's imports,
attributes, test lemmas and unrelated declarations are left out here.
The `sorry` marks the statement to be proved; it is not a proof.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem40

variable {d : ℕ}

/-- The sum of $\operatorname{tr} W$ over all words $W$ with $n$ letters $A$ and $m$ letters $B$.
A word is a map `w : Fin (n + m) → Bool` with exactly $n$ values `true`, where `true` stands for
$A$. This sum is the coefficient of $t^n s^m$ in $\operatorname{tr}(tA + sB)^{n+m}$. -/
noncomputable def wordTraceSum (A B : Matrix (Fin d) (Fin d) ℂ) (n m : ℕ) : ℂ :=
  ∑ w ∈ Finset.univ.filter
      (fun w : Fin (n + m) → Bool => (Finset.univ.filter (w · = true)).card = n),
    (List.ofFn fun i => if w i then A else B).prod.trace

/-- The average $p_{nm}(A, B)$ of $\operatorname{tr} W$ over all $\binom{n+m}{n}$ words $W$ with
$n$ letters $A$ and $m$ letters $B$. -/
noncomputable def wordTraceAverage (A B : Matrix (Fin d) (Fin d) ℂ) (n m : ℕ) : ℂ :=
  wordTraceSum A B n m / (n + m).choose n

/--
**Open Quantum Problem 40, upper bound.** Is $\operatorname{tr}(A^n B^m) \ge p_{nm}(A, B)$ for all
positive semidefinite $A, B$ and $n, m \ge 0$?

No. Cha and Lee [CL26, Corollary 2] give $3 \times 3$ positive semidefinite matrices $A_x, B_x$ with
$p_{nm}(A_x, B_x) / \operatorname{tr}(A_x^n B_x^m) \to \infty$ as $x \to 0$, for all $n, m \ge 5$.
Both sides are real, so we compare real parts.
-/
theorem refined_bmv.parts.upper :
    ¬ ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ), A.PosSemidef → B.PosSemidef → ∀ n m : ℕ,
      (wordTraceAverage A B n m).re ≤ (A ^ n * B ^ m).trace.re := by
  sorry

end OpenQuantumProblem40

end
