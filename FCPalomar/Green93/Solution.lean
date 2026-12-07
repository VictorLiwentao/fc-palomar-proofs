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
public import FCPalomar.Green93.OdlyzkoPoonen.MainResults

/-!
# Ben Green's Open Problem 93: the Odlyzko–Poonen conjecture

This file proves `Green93.green_93`: the probability that
$1 + a_1 x + \cdots + a_{n-1} x^{n-1} + x^n$ is irreducible, for independent uniform
$a_i \in \{0, 1\}$, tends to $1$.

The theorem is due to Constantin Kogler (*The Odlyzko–Poonen conjecture on irreducibility of random
polynomials*, arXiv:2609.26771, Theorem 1.1). Its Lean proof is Kogler's formalization
`ckkogler/odlyzko-poonen-lean`, vendored under `FCPalomar/Green93/OdlyzkoPoonen/` with its import
closure and ported to the module system. That library states the limit as
`OdlyzkoPoonen.irreducibility_and_reducibility_asymptotic`, for the pushforward
`binaryProbability (n - 1)` of uniform internal bits and irreducibility over $\mathbb{Q}$.

This file adds the bridge to `irreducibleProb 1 n` (`irreducibleProb_one_succ`). A coefficient
vector with nonzero constant term has constant term $1$, and its other $n - 1$ coefficients are
exactly the internal bits of Kogler's model (`toCoeffs`, `ofCoeffs`). The polynomial is monic, so
Gauss's lemma (`Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast`) identifies
irreducibility over $\mathbb{Z}$ with irreducibility over $\mathbb{Q}$.
-/

@[expose] public section

open Polynomial Filter
open scoped Topology

namespace Green93

/--
`monicPoly a` is the monic polynomial $X^n + a_{n-1} X^{n-1} + \cdots + a_1 X + a_0 \in
\mathbb{Z}[X]$ with lower coefficients `a j`, $0 \le j < n$.
-/
noncomputable def monicPoly {n : ℕ} (a : Fin n → ℕ) : ℤ[X] :=
  X ^ n + ∑ j : Fin n, C (a j : ℤ) * X ^ (j : ℕ)

open scoped Classical in
/--
`irreducibleProb M n` is the probability that the random monic polynomial
$$X^n + a_{n-1} X^{n-1} + \cdots + a_1 X + a_0$$
of degree $n$ is irreducible, where $a_0, \dots, a_{n-1}$ are chosen uniformly from
$\{0, 1, \dots, M\}$, conditioned on the constant term $a_0$ being nonzero. It is a quotient of
two finite counts over the coefficient vectors `a : Fin n → Fin (M + 1)`.

The polynomial is monic, so by Gauss's lemma it is irreducible in $\mathbb{Z}[X]$ if and only if it
is irreducible over $\mathbb{Q}$ (for $n \ge 1$). For $M = 1$ the constant term is $1$ and
`irreducibleProb 1 n` is the probability $p_n$ of [Gr24, Problem 93] that
$1 + a_1 x + \cdots + a_{n-1} x^{n-1} + x^n$ is irreducible for i.i.d. uniform
$a_i \in \{0, 1\}$.
-/
noncomputable def irreducibleProb (M n : ℕ) : ℝ :=
  ((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
      (monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
        Irreducible (monicPoly fun j ↦ (a j : ℕ))).card : ℝ) /
    (Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
      (monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).card

namespace Bridge

/-- The coefficient vector with constant term `1` and internal bits `w`. -/
def toCoeffs {m : ℕ} (w : Fin m → Bool) : Fin (m + 1) → Fin (1 + 1) :=
  Fin.cons 1 fun i ↦ if w i then 1 else 0

/-- The internal bits of a coefficient vector. -/
def ofCoeffs {m : ℕ} (a : Fin (m + 1) → Fin (1 + 1)) : Fin m → Bool :=
  fun i ↦ decide (a i.succ = 1)

lemma coeff_zero_monicPoly {m : ℕ} (a : Fin (m + 1) → Fin (1 + 1)) :
    (monicPoly fun j ↦ (a j : ℕ)).coeff 0 = ((a 0 : ℕ) : ℤ) := by
  simp [monicPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
    Fin.sum_univ_succ]

lemma monicPoly_toCoeffs {m : ℕ} (w : Fin m → Bool) :
    (monicPoly fun j ↦ (toCoeffs w j : ℕ)) = OdlyzkoPoonen.wordPolynomial w := by
  have h : ∀ i : Fin m, (((if w i then (1 : Fin (1 + 1)) else 0 : Fin (1 + 1)) : ℕ) : ℤ) =
      OdlyzkoPoonen.bitValue (w i) := by
    intro i; cases w i <;> rfl
  simp only [monicPoly, OdlyzkoPoonen.wordPolynomial, OdlyzkoPoonen.interiorPolynomial,
    Fin.sum_univ_succ, toCoeffs, Fin.cons_zero, Fin.cons_succ, Fin.val_succ, h]
  simp only [Fin.val_zero, Fin.isValue, Fin.val_one, Nat.cast_one, map_one, pow_zero, mul_one]
  ring

lemma ofCoeffs_toCoeffs {m : ℕ} (w : Fin m → Bool) : ofCoeffs (toCoeffs w) = w := by
  funext i; cases h : w i <;> simp [ofCoeffs, toCoeffs, h]

lemma fin_two_cases (x : Fin (1 + 1)) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

lemma toCoeffs_ofCoeffs {m : ℕ} (a : Fin (m + 1) → Fin (1 + 1)) (ha : a 0 ≠ 0) :
    toCoeffs (ofCoeffs a) = a := by
  funext k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · rcases fin_two_cases (a 0) with h | h
    · exact absurd h ha
    · simp [toCoeffs, h]
  · rcases fin_two_cases (a i.succ) with h | h <;> simp [toCoeffs, ofCoeffs, h]

lemma irreducible_wordPolynomial_iff {m : ℕ} (w : Fin m → Bool) :
    Irreducible (OdlyzkoPoonen.wordPolynomial w) ↔
      Irreducible ((OdlyzkoPoonen.wordPolynomial w).map (Int.castRingHom ℚ)) :=
  Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (OdlyzkoPoonen.wordPolynomial_endpoints w).monic.isPrimitive

open scoped Classical in
/-- The bridge: `irreducibleProb 1 (m + 1)` is Kogler's `binaryProbability m` of irreducibility
over `ℚ`. -/
theorem irreducibleProb_one_succ (m : ℕ) :
    irreducibleProb 1 (m + 1) = OdlyzkoPoonen.binaryProbability m
      (fun P ↦ Irreducible (P.map (Int.castRingHom ℚ))) := by
  have hnum : (Finset.univ.filter fun a : Fin (m + 1) → Fin (1 + 1) ↦
      (monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
        Irreducible (monicPoly fun j ↦ (a j : ℕ))).card =
      (Finset.univ.filter fun w : Fin m → Bool ↦
        Irreducible ((OdlyzkoPoonen.wordPolynomial w).map (Int.castRingHom ℚ))).card := by
    refine Finset.card_nbij' ofCoeffs toCoeffs ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        coeff_zero_monicPoly] at ha ⊢
      have ha0 : a 0 ≠ 0 := fun h ↦ ha.1 (by simp [h])
      rw [← irreducible_wordPolynomial_iff, ← monicPoly_toCoeffs, toCoeffs_ofCoeffs a ha0]
      exact ha.2
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        coeff_zero_monicPoly] at hw ⊢
      refine ⟨by simp [toCoeffs], ?_⟩
      rw [monicPoly_toCoeffs, irreducible_wordPolynomial_iff]
      exact hw
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        coeff_zero_monicPoly] at ha
      exact toCoeffs_ofCoeffs a fun h ↦ ha.1 (by simp [h])
    · intro w _
      exact ofCoeffs_toCoeffs w
  have hden : (Finset.univ.filter fun a : Fin (m + 1) → Fin (1 + 1) ↦
      (monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).card = 2 ^ m := by
    have : (Finset.univ.filter fun a : Fin (m + 1) → Fin (1 + 1) ↦
        (monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).card =
        (Finset.univ : Finset (Fin m → Bool)).card := by
      refine Finset.card_nbij' ofCoeffs toCoeffs ?_ ?_ ?_ ?_
      · intro a _; simp
      · intro w _
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          coeff_zero_monicPoly]
        simp [toCoeffs]
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          coeff_zero_monicPoly] at ha
        exact toCoeffs_ofCoeffs a fun h ↦ ha (by simp [h])
      · intro w _
        exact ofCoeffs_toCoeffs w
    rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [OdlyzkoPoonen.binaryProbability, OdlyzkoPoonen.uniformProbability, irreducibleProb]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hden, hnum]

end Bridge

/--
Is a random polynomial with coefficients in $\{0,1\}$ and nonzero constant term almost surely
irreducible?

More precisely, writing $p_n$ for the probability that
$1 + a_1 x + \cdots + a_{n-1} x^{n-1} + x^n$ is irreducible, where the $a_i$ are independent and
take the values $0$ and $1$ with equal probability, does $p_n \to 1$?

The probability $p_n$ is `irreducibleProb 1 n`. The conjecture is due to Odlyzko and Poonen
[BrVa19, Section 1].
-/
theorem green_93 : Tendsto (fun n : ℕ ↦ irreducibleProb 1 n) atTop (𝓝 1) := by
  refine OdlyzkoPoonen.irreducibility_and_reducibility_asymptotic.1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Bridge.irreducibleProb_one_succ]
  simp

end Green93

end
