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
# Challenge: OEIS A381355, divisibility by the n-th prime (Hanna's conjecture)

Copied from `FormalConjectures/OEIS/381355.lean` in google-deepmind/formal-conjectures at commit `c46d44096e5ae5cac330a549718bcc8c6dede93b` (The Formal Conjectures Authors, Apache-2.0). Only imports, attributes, the linter option, API and test lemmas and unrelated declarations are left out.
One change is needed for the newer Mathlib: `a` writes `derivative series` where upstream writes `derivative ℤ series`, because `PowerSeries.derivative` now takes its coefficient ring implicitly.
The `sorry` marks the statement to be proved; it is not a proof.
-/

@[expose] public section

namespace OeisA381355

open PowerSeries

/-- The $n$-th prime, indexed from $p_1=2$. -/
noncomputable def primeN (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The coefficients of $F$, obtained successively from $[x^n]F(x)^{p_n}=0$. -/
noncomputable def f : ℕ → ℤ :=
  Nat.strongRec fun n ih =>
    if n = 0 then 1
    else if n = 1 then 1
    else
      -(coeff n
          (PowerSeries.mk (fun k => if h : k < n then ih k h else 0) ^ primeN n) /
        (primeN n : ℤ))

/-- The generating function of A381353. -/
noncomputable def series : PowerSeries ℤ := PowerSeries.mk f

/-- The coefficients of $xF'(x)/F(x)$. -/
noncomputable def a (n : ℕ) : ℤ :=
  coeff n (X * derivative series * invOfUnit series 1)

/--
"Conjecture: $a(n)$ is divisible by $\operatorname{prime}(n)$ for $n > 1$."
- Paul D. Hanna, Mar 11 2025.

Proved and formalized in Lean by Wentao Li, with AI assistance; see [Li26].
-/
theorem conjecture (n : ℕ) (hn : 1 < n) : (primeN n : ℤ) ∣ a n := by
  sorry

end OeisA381355

end
