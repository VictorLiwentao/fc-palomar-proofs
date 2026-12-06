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
# Challenge: counterexamples to three OEIS conjectures of Peter Bala

Each section states one conjecture from an OEIS entry, with the entry's definitions, and asks
for its negation. Each refutation is a finite computation.

* **A333564** (P. Bala). The entry conjectures $a(np^k) \equiv a(np^{k-1}) \pmod{p^{3k}}$
  for primes $p \ge 3$ and $n, k \ge 1$. Bala adds that, for integer $r$ and positive integer
  $s$, the sequence $a(r,s;n) = 2^{rn}\sum_{k=0}^{sn-1}(-1)^{sn-1+k}\binom{n+k}{k}^r$
  "satisfies the same congruences". We read this as the modulus $p^{3k}$ for all primes
  $p \ge 3$. The revision history fixes this reading: revision 2 (Bala, Apr 7 2020) wrote "the
  same supercongruences", with the main conjecture for $p \ge 5$; revision 3 (Bala, Apr 9 2020)
  changed the main conjecture to $p \ge 3$; revision 24 (Oct 6 2021) replaced "supercongruences"
  by "congruences" in a global edit. Under the weaker reading modulo $p^k$ the counterexample
  does not apply.
  We state the clause for $r \ge 1$ only, where the values are integers. This is a special
  case of Bala's clause, so its failure refutes his clause.
* **A034171** (P. Bala). With offset $1$, $c(n) = \mathrm{A034171}(n-1)$, Bala conjectures
  $c(pn) \equiv c(n) \pmod{p^2}$ for every prime $p \equiv 1 \pmod 3$ and every $n \ge 1$
  that is not of the form $mp + k$ with $0 \le m \le (p-1)/3$ and $1 \le k \le (p-1)/3$.
* **A298799** (P. Bala). For the expansion $a(n)$ of $(1-27x)^{-1/9}$, the same statement
  for primes $p \equiv 1 \pmod 9$, with $(p-1)/9$ in place of $(p-1)/3$.

The sequences A034171 and A298799 are defined over $\mathbb{Q}$. Their values are integers, so
a congruence modulo $p^2$ says that the difference is $p^2$ times an integer.

Written for this package from the OEIS entries; not copied from an existing formalization.
The `sorry`s mark the statements to be proved; they are not proofs.

*References:*
- Peter Bala, [A333564](https://oeis.org/A333564), April 7, 2020 (revision history:
  revisions 2, 3 and 24).
- Peter Bala, comments in [A034171](https://oeis.org/A034171) and
  [A298799](https://oeis.org/A298799), December 23, 2019.
-/

@[expose] public section

namespace OeisDisproofs

section A333564

/-- Bala's family in OEIS A333564:
$a(r,s;n) = 2^{rn}\sum_{k=0}^{sn-1}(-1)^{sn-1+k}\binom{n+k}{k}^r$.
The entry is the case $r = s = 1$. -/
def a333564 (r s n : ℕ) : ℤ :=
  2 ^ (r * n) * ∑ k ∈ Finset.range (s * n), (-1) ^ (s * n - 1 + k) * ((n + k).choose k : ℤ) ^ r

/-- Bala's general clause in OEIS A333564, read with the modulus $p^{3k}$ and for $r \ge 1$:
for all $r, s \ge 1$, every prime $p \ge 3$ and all $n, k \ge 1$,
$a(r,s;np^k) \equiv a(r,s;np^{k-1}) \pmod{p^{3k}}$. -/
def Conj333564 : Prop :=
  ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    a333564 r s (n * p ^ k) ≡ a333564 r s (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (3 * k)]

/-- Bala's general clause in OEIS A333564 is false. -/
theorem not_conj333564 : ¬ Conj333564 := by
  sorry

end A333564

section BalaException

/-- Bala's exceptional set in A034171 ($d = 3$) and A298799 ($d = 9$): the numbers
$n = mp + k$ with $0 \le m \le (p-1)/d$ and $1 \le k \le (p-1)/d$. -/
def balaException (d p n : ℕ) : Prop :=
  ∃ m k : ℕ, n = m * p + k ∧ m ≤ (p - 1) / d ∧ 1 ≤ k ∧ k ≤ (p - 1) / d

end BalaException

section A034171

/-- OEIS A034171, offset $0$: $a(n) = 3^n\,\mathrm{A007559}(n+1)/(n+1)!$, where
$\mathrm{A007559}(n+1) = \prod_{k=0}^{n}(3k+1) = (3n+1)!!!$ is a triple factorial. -/
def a034171 (n : ℕ) : ℚ :=
  3 ^ n * (∏ k ∈ Finset.range (n + 1), (3 * k + 1 : ℚ)) / (n + 1).factorial

/-- Bala's conjecture in OEIS A034171, with his offset $1$, so that his $a(n)$ is
`a034171 (n - 1)`: for every prime $p \equiv 1 \pmod 3$ and every $n \ge 1$ outside his
exceptional set, $a(pn) \equiv a(n) \pmod{p^2}$. -/
def Conj034171 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ n : ℕ, 1 ≤ n → ¬ balaException 3 p n →
    ∃ t : ℤ, a034171 (p * n - 1) - a034171 (n - 1) = (p : ℚ) ^ 2 * t

/-- Bala's conjecture in OEIS A034171 is false. -/
theorem not_conj034171 : ¬ Conj034171 := by
  sorry

end A034171

section A298799

open PowerSeries

/-- $A(x) = (1 - 27x)^{-1/9}$, the generating function of OEIS A298799: the power series with
constant term $1$ and $A(x)^9 (1 - 27x) = 1$. -/
def IsGF298799 (A : ℚ⟦X⟧) : Prop :=
  constantCoeff A = 1 ∧ A ^ 9 * (1 - 27 * X) = 1

/-- Bala's conjecture in OEIS A298799 for a sequence $a$: for every prime $p \equiv 1 \pmod 9$
and every $n \ge 1$ outside his exceptional set, $a(pn) \equiv a(n) \pmod{p^2}$. -/
def Conj298799 (a : ℕ → ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p % 9 = 1 → ∀ n : ℕ, 1 ≤ n → ¬ balaException 9 p n →
    ∃ t : ℤ, a (p * n) - a n = (p : ℚ) ^ 2 * t

/-- Exactly one power series is $(1 - 27x)^{-1/9}$. -/
theorem existsUnique_isGF298799 : ∃! A : ℚ⟦X⟧, IsGF298799 A := by
  sorry

/-- Bala's conjecture in OEIS A298799 is false. -/
theorem not_conj298799 (A : ℚ⟦X⟧) (hA : IsGF298799 A) : ¬ Conj298799 (fun n => coeff n A) := by
  sorry

end A298799

end OeisDisproofs

end
