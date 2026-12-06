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
# Counterexamples to three OEIS conjectures of Peter Bala

This file refutes three conjectures from OEIS entries. The statements and the readings chosen are
explained in `Challenge.lean`. Each refutation is one or a few kernel computations by
`decide +kernel`.

*A333564.* At $(r, s, p, n, k) = (2, 1, 3, 1, 1)$ the clause asks
$a(2,1;3) \equiv a(2,1;1) \pmod{27}$. Here $a(2,1;1) = 4$ and
$a(2,1;3) = 2^6(1 - 16 + 100) = 5440$, and $5436 \equiv 9 \pmod{27}$.

*A034171.* Take $p = 7$ and $n = 50 = 7^2 + 1$. Bala's exceptions for $p = 7$ are
$mp + k$ with $m, k \le 2$, so they are at most $16$, and $50$ is not one of them. The kernel
evaluates the numerator $3^m\prod_{k \le m}(3k+1)$ and the denominator $(m+1)!$ exactly, with
tail-recursive products, for $m = 349$ and $m = 49$. It checks that each denominator divides its
numerator, so both values are natural numbers, and that their residues modulo $49$ are $31$ and
$17$. Their difference is $14 \not\equiv 0 \pmod{49}$.

*A298799.* First the generating function. If $A(0) = 1$ and $A^9(1 - 27x) = 1$, then
differentiating gives $A^8\bigl(9(1 - 27x)A' - 27A\bigr) = 0$. Power series over $\mathbb{Q}$
have no zero divisors and $A \ne 0$, so $(1 - 27x)A' = 3A$. In coefficients this is
$(n+1)a(n+1) = (27n + 3)a(n)$, so $a(n) = 3^n\prod_{k<n}(9k+1)/n!$ by induction. This gives
uniqueness. For existence, let $B$ be the series with these coefficients. The recurrence gives
$(1 - 27x)B' = 3B$, so $B^9(1 - 27x)$ has derivative $9B^8 \cdot 3B - 27B^9 = 0$ and constant
term $1$; hence it is $1$. Then take $p = 19$ and $n = 362 = 19^2 + 1$, which is not an
exception (those are at most $40$). As for A034171, the kernel computes $a(6878)$, a number with
$9841$ digits, and $a(362)$ exactly. Their residues modulo $361$ are $218$ and $294$, and the
difference is $285 \not\equiv 0 \pmod{361}$.

*Sanity checks.* The file also checks the first terms of each sequence against the entries:
$a(1,1;n)$ for $n \le 5$ and the first six terms of A034171 and A298799.

*References:*
- Peter Bala, [A333564](https://oeis.org/A333564), April 7, 2020.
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

/-- The entry's first terms: $a(1,1;n) = 2, 8, 56, 384, 2752$ for $n = 1, \dots, 5$. -/
example : (List.range 5).map (fun n => a333564 1 1 (n + 1)) = [2, 8, 56, 384, 2752] := by
  decide +kernel

/-- Bala's general clause in OEIS A333564 is false. -/
theorem not_conj333564 : ¬ Conj333564 := by
  intro h
  have := h 2 1 (by norm_num) le_rfl 3 Nat.prime_three le_rfl 1 1 le_rfl le_rfl
  revert this
  decide +kernel

end A333564

section KernelArithmetic

/-- `prodAux c n acc = acc * ∏_{k < n} (c k + 1)`, computed tail-recursively. -/
def prodAux (c : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => prodAux c n (acc * (c * n + 1))

theorem prodAux_eq (c n acc : ℕ) :
    prodAux c n acc = acc * ∏ k ∈ Finset.range n, (c * k + 1) := by
  induction n generalizing acc with
  | zero => simp [prodAux]
  | succ n ih => rw [prodAux, ih, Finset.prod_range_succ]; ring

/-- `factAux n acc = acc * n!`, computed tail-recursively. -/
def factAux : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => factAux n (acc * (n + 1))

theorem factAux_eq (n acc : ℕ) : factAux n acc = acc * n.factorial := by
  induction n generalizing acc with
  | zero => simp [factAux]
  | succ n ih => rw [factAux, ih, Nat.factorial_succ]; ring

/-- If `D ∣ N`, the rational number `N / D` is the natural number `N / D`. -/
theorem cast_div_of_mod_eq_zero {N D : ℕ} (hD : D ≠ 0) (h : N % D = 0) :
    (N : ℚ) / D = ((N / D : ℕ) : ℚ) :=
  (Nat.cast_div (Nat.dvd_of_mod_eq_zero h) (by exact_mod_cast hD)).symm

/-- $3^m\prod_{k<n}(ck+1)/n!$ as a quotient of natural numbers that the kernel evaluates. -/
theorem prod_div_factorial_eq (c m n : ℕ) :
    (3 : ℚ) ^ m * (∏ k ∈ Finset.range n, ((c : ℚ) * k + 1)) / n.factorial =
      ((3 ^ m * prodAux c n 1 : ℕ) : ℚ) / (factAux n 1 : ℕ) := by
  rw [prodAux_eq, factAux_eq]
  push_cast
  simp

end KernelArithmetic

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

theorem a034171_eq (n : ℕ) :
    a034171 n = ((3 ^ n * prodAux 3 (n + 1) 1 : ℕ) : ℚ) / (factAux (n + 1) 1 : ℕ) := by
  rw [a034171, ← prod_div_factorial_eq]
  push_cast
  rfl

/-- The entry's first terms $1, 6, 42, 315, 2457, 19656$. -/
example : (List.range 6).map a034171 = [1, 6, 42, 315, 2457, 19656] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, a034171_eq]
  norm_num [prodAux, factAux]

/-- Bala's conjecture in OEIS A034171 is false. -/
theorem not_conj034171 : ¬ Conj034171 := by
  intro h
  have hex : ¬ balaException 3 7 50 := by
    rintro ⟨m, k, h1, h2, h3, h4⟩
    norm_num at h2 h4
    omega
  obtain ⟨t, ht⟩ := h 7 (by norm_num) (by norm_num) 50 (by norm_num) hex
  norm_num only at ht
  rw [a034171_eq, a034171_eq, cast_div_of_mod_eq_zero (by decide +kernel) (by decide +kernel),
    cast_div_of_mod_eq_zero (by decide +kernel) (by decide +kernel)] at ht
  have h1 : (3 ^ 349 * prodAux 3 (349 + 1) 1 / factAux (349 + 1) 1) % 49 = 31 := by
    decide +kernel
  have h2 : (3 ^ 49 * prodAux 3 (49 + 1) 1 / factAux (49 + 1) 1) % 49 = 17 := by
    decide +kernel
  generalize 3 ^ 349 * prodAux 3 (349 + 1) 1 / factAux (349 + 1) 1 = x at ht h1
  generalize 3 ^ 49 * prodAux 3 (49 + 1) 1 / factAux (49 + 1) 1 = y at ht h2
  have : (x : ℤ) - y = 49 * t := by exact_mod_cast ht
  omega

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

/-- The product formula $a(n) = 3^n\prod_{k<n}(9k+1)/n!$ of OEIS A298799. -/
noncomputable def f298799 (n : ℕ) : ℚ :=
  3 ^ n * (∏ k ∈ Finset.range n, (9 * k + 1 : ℚ)) / n.factorial

theorem f298799_zero : f298799 0 = 1 := by simp [f298799]

theorem f298799_succ (n : ℕ) : f298799 (n + 1) * (n + 1) = (27 * n + 3) * f298799 n := by
  simp only [f298799, Finset.prod_range_succ, Nat.factorial_succ, pow_succ, Nat.cast_mul]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem f298799_eq (n : ℕ) :
    f298799 n = ((3 ^ n * prodAux 9 n 1 : ℕ) : ℚ) / (factAux n 1 : ℕ) := by
  rw [f298799, ← prod_div_factorial_eq]
  push_cast
  rfl

theorem ofNat_eq_C (m : ℕ) [m.AtLeastTwo] : (OfNat.ofNat m : ℚ⟦X⟧) = C (OfNat.ofNat m : ℚ) :=
  (map_ofNat C m).symm

/-- $(1 - 27x)A' = 3A$ holds if and only if $(n+1)a(n+1) = (27n+3)a(n)$ for every $n$. -/
theorem derivative_eq_iff_coeff (A : ℚ⟦X⟧) :
    d⁄dX A * (1 - 27 * X) = 3 * A ↔
      ∀ n : ℕ, coeff (n + 1) A * (n + 1) = (27 * n + 3) * coeff n A := by
  have key : ∀ n : ℕ, coeff n (d⁄dX A * (1 - 27 * X)) - coeff n (3 * A) =
      coeff (n + 1) A * (n + 1) - (27 * n + 3) * coeff n A := by
    intro n
    have e : d⁄dX A * (1 - 27 * X) = d⁄dX A - C (27 : ℚ) * (d⁄dX A * X) := by
      rw [ofNat_eq_C 27]; ring
    rw [e, map_sub, coeff_derivative, ofNat_eq_C 3, coeff_C_mul, coeff_C_mul]
    rcases n with _ | m
    · simp
    · rw [coeff_succ_mul_X, coeff_derivative]
      push_cast
      ring
  constructor
  · intro h n
    have := key n
    rw [h, sub_self] at this
    linarith
  · intro h
    ext n
    have := key n
    rw [h n, sub_self] at this
    linarith

theorem derivative_one_sub_27X : d⁄dX (1 - 27 * X : ℚ⟦X⟧) = -27 := by
  rw [map_sub, derivative_one, ofNat_eq_C 27, Derivation.leibniz, derivative_C, derivative_X]
  simp

theorem derivative_eq_of_isGF298799 {A : ℚ⟦X⟧} (hA : IsGF298799 A) :
    d⁄dX A * (1 - 27 * X) = 3 * A := by
  obtain ⟨h0, h⟩ := hA
  have hd := congrArg (d⁄dX) h
  rw [Derivation.leibniz, derivative_one, derivative_pow, derivative_one_sub_27X] at hd
  simp only [smul_eq_mul, Nat.cast_ofNat] at hd
  norm_num at hd
  have hA0 : A ≠ 0 := by
    intro h'
    rw [h', map_zero] at h0
    exact zero_ne_one h0
  have : A ^ 8 * (9 * (d⁄dX A * (1 - 27 * X) - 3 * A)) = 0 := by
    linear_combination hd
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 (pow_ne_zero _ hA0)
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (by rw [ofNat_eq_C 9]; exact (map_ne_zero C).mpr (by norm_num))
    · exact sub_eq_zero.mp h2

/-- Every solution has the coefficients $3^n\prod_{k<n}(9k+1)/n!$. -/
theorem coeff_eq_of_isGF298799 {A : ℚ⟦X⟧} (hA : IsGF298799 A) (n : ℕ) :
    coeff n A = f298799 n := by
  have hrec := (derivative_eq_iff_coeff A).mp (derivative_eq_of_isGF298799 hA)
  induction n with
  | zero => simpa [f298799_zero] using hA.1
  | succ n ih =>
    have h1 := hrec n
    rw [ih] at h1
    have : (n + 1 : ℚ) ≠ 0 := by positivity
    calc coeff (n + 1) A = coeff (n + 1) A * (n + 1) / (n + 1) := by field_simp
      _ = f298799 (n + 1) * (n + 1) / (n + 1) := by rw [h1, f298799_succ]
      _ = f298799 (n + 1) := by field_simp

theorem isGF298799_mk : IsGF298799 (mk f298799) := by
  have hB : d⁄dX (mk f298799) * (1 - 27 * X) = 3 * mk f298799 := by
    rw [derivative_eq_iff_coeff]
    intro n
    simp only [coeff_mk]
    exact f298799_succ n
  refine ⟨by simp [f298799_zero], ?_⟩
  apply derivative.ext
  · rw [Derivation.leibniz, derivative_one, derivative_pow, derivative_one_sub_27X]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    norm_num
    linear_combination (9 * mk f298799 ^ 8) * hB
  · simp [f298799_zero]

/-- Exactly one power series is $(1 - 27x)^{-1/9}$. -/
theorem existsUnique_isGF298799 : ∃! A : ℚ⟦X⟧, IsGF298799 A := by
  refine ⟨mk f298799, isGF298799_mk, fun A hA => ?_⟩
  ext n
  rw [coeff_eq_of_isGF298799 hA, coeff_mk]

/-- The entry's first terms $1, 3, 45, 855, 17955, 398601$. -/
example (A : ℚ⟦X⟧) (hA : IsGF298799 A) :
    (List.range 6).map (fun n => coeff n A) = [1, 3, 45, 855, 17955, 398601] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, coeff_eq_of_isGF298799 hA, f298799_eq]
  norm_num [prodAux, factAux]

/-- Bala's conjecture in OEIS A298799 is false. -/
theorem not_conj298799 (A : ℚ⟦X⟧) (hA : IsGF298799 A) : ¬ Conj298799 (fun n => coeff n A) := by
  intro h
  have hex : ¬ balaException 9 19 362 := by
    rintro ⟨m, k, h1, h2, h3, h4⟩
    norm_num at h2 h4
    omega
  obtain ⟨t, ht⟩ := h 19 (by norm_num) (by norm_num) 362 (by norm_num) hex
  simp only [coeff_eq_of_isGF298799 hA] at ht
  norm_num only at ht
  rw [f298799_eq, f298799_eq, cast_div_of_mod_eq_zero (by decide +kernel) (by decide +kernel),
    cast_div_of_mod_eq_zero (by decide +kernel) (by decide +kernel)] at ht
  have h1 : (3 ^ 6878 * prodAux 9 6878 1 / factAux 6878 1) % 361 = 218 := by
    decide +kernel
  have h2 : (3 ^ 362 * prodAux 9 362 1 / factAux 362 1) % 361 = 294 := by
    decide +kernel
  generalize 3 ^ 6878 * prodAux 9 6878 1 / factAux 6878 1 = x at ht h1
  generalize 3 ^ 362 * prodAux 9 362 1 / factAux 362 1 = y at ht h2
  have : (x : ℤ) - y = 361 * t := by exact_mod_cast ht
  omega

end A298799

end OeisDisproofs

end
