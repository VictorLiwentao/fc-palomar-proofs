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
# Open Quantum Problem 40: the upper bound fails

This file proves the statement `OpenQuantumProblem40.refined_bmv.parts.upper`: it is not true that
$\operatorname{tr}(A^n B^m) \ge p_{nm}(A, B)$ for all positive semidefinite matrices $A, B$ and all
$n, m \ge 0$, where $p_{nm}(A, B)$ is the average of $\operatorname{tr} W$ over the
$\binom{n+m}{n}$ words $W$ with $n$ letters $A$ and $m$ letters $B$.

The counterexample is the one-parameter family of Cha and Lee [CL26, §II]:
$$A_x = \begin{pmatrix}1&0&0\\0&x&-x\\0&-x&x\end{pmatrix},\qquad
  B_x = \begin{pmatrix}x&-x&0\\-x&x&0\\0&0&1\end{pmatrix},$$
with $n = m = 5$ and $x = 10^{-4}$. Two changes keep the certificate small.

* Conjugating by $D = \operatorname{diag}(1, -1, 1)$ (so $D^2 = 1$) changes no trace of a word and
  makes both matrices entrywise nonnegative. Then every word has a nonnegative trace, so the sum of
  all word traces is at least the trace of one word.
* Both sides are homogeneous of degree $n + m = 10$ in $(A, B)$, so we scale by $10^4$ and work with
  the integer matrices `chaLeeA` and `chaLeeB`.

By Cha and Lee [CL26, Proposition 1], $\operatorname{tr}(A^5 B^5) = 32 \cdot 10^{20} + 256$ for these
matrices. The single word $BBBABAAABA$ has trace $1000800160008006400640016$, which exceeds
$\binom{10}{5} \operatorname{tr}(A^5 B^5) = 252 \cdot (32 \cdot 10^{20} + 256)$. Both matrices are
positive semidefinite, as $M^* M$ for explicit $M$.

*Reference:*
* [CL26] H. Cha and J. Lee, *One-parameter counterexamples to the refined Bessis-Moussa-Villani
  conjecture*, [arXiv:2603.19927](https://arxiv.org/abs/2603.19927) (2026).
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

/-- A product of entrywise nonnegative matrices is entrywise nonnegative. -/
theorem list_prod_apply_nonneg (L : List (Matrix (Fin d) (Fin d) ℂ))
    (hL : ∀ M ∈ L, ∀ i j, 0 ≤ M i j) (i j : Fin d) : 0 ≤ L.prod i j := by
  induction L generalizing i j with
  | nil =>
    simp only [List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons M L ih =>
    rw [List.prod_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ =>
      mul_nonneg (hL M (by simp) i l) (ih (fun N hN => hL N (by simp [hN])) l j)

/-- An entrywise nonnegative matrix has a trace with nonnegative real part. -/
theorem trace_re_nonneg_of_apply_nonneg (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ i j, 0 ≤ M i j) : 0 ≤ M.trace.re :=
  (Complex.nonneg_iff.1 (Finset.sum_nonneg fun i _ => hM i i)).1

/-- $10^4 D A_x D$ with $x = 10^{-4}$ and $D = \operatorname{diag}(1, -1, 1)$. -/
def chaLeeA : Matrix (Fin 3) (Fin 3) ℂ := !![10000, 0, 0; 0, 1, 1; 0, 1, 1]

/-- $10^4 D B_x D$ with $x = 10^{-4}$ and $D = \operatorname{diag}(1, -1, 1)$. -/
def chaLeeB : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 0; 1, 1, 0; 0, 0, 10000]

theorem chaLeeA_eq : chaLeeA = (!![100, 0, 0; 0, 1, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ)ᴴ *
    !![100, 0, 0; 0, 1, 1; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chaLeeA, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, map_ofNat]

theorem chaLeeB_eq : chaLeeB = (!![1, 1, 0; 0, 0, 100; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ)ᴴ *
    !![1, 1, 0; 0, 0, 100; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chaLeeB, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, map_ofNat]

theorem chaLeeA_posSemidef : chaLeeA.PosSemidef := by
  rw [chaLeeA_eq]; exact Matrix.posSemidef_conjTranspose_mul_self _

theorem chaLeeB_posSemidef : chaLeeB.PosSemidef := by
  rw [chaLeeB_eq]; exact Matrix.posSemidef_conjTranspose_mul_self _

theorem chaLeeA_apply_nonneg (i j : Fin 3) : 0 ≤ chaLeeA i j := by
  fin_cases i <;> fin_cases j <;> simp [chaLeeA]

theorem chaLeeB_apply_nonneg (i j : Fin 3) : 0 ≤ chaLeeB i j := by
  fin_cases i <;> fin_cases j <;> simp [chaLeeB]

/-- Every word in `chaLeeA` and `chaLeeB` has a trace with nonnegative real part. -/
theorem word_trace_re_nonneg {k : ℕ} (w : Fin k → Bool) :
    0 ≤ (List.ofFn fun i => if w i then chaLeeA else chaLeeB).prod.trace.re := by
  refine trace_re_nonneg_of_apply_nonneg _ (list_prod_apply_nonneg _ ?_)
  intro M hM i j
  obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hM
  split_ifs
  · exact chaLeeA_apply_nonneg i j
  · exact chaLeeB_apply_nonneg i j

/-- The word $BBBABAAABA$. -/
def chaLeeWord : Fin (5 + 5) → Bool := ![false, false, false, true, false, true, true, true, false, true]

theorem chaLeeWord_trace :
    (List.ofFn fun i => if chaLeeWord i then chaLeeA else chaLeeB).prod.trace =
      1000800160008006400640016 := by
  simp [List.ofFn_succ, chaLeeWord, chaLeeA, chaLeeB, Matrix.trace_fin_three]
  norm_num

theorem chaLee_trace_pow :
    (chaLeeA ^ 5 * chaLeeB ^ 5).trace = 3200000000000000000256 := by
  simp [pow_succ, chaLeeA, chaLeeB, Matrix.trace_fin_three]
  norm_num

theorem wordTraceSum_chaLee_re :
    1000800160008006400640016 ≤ (wordTraceSum chaLeeA chaLeeB 5 5).re := by
  have hmem : chaLeeWord ∈ Finset.univ.filter
      (fun w : Fin (5 + 5) → Bool => (Finset.univ.filter (w · = true)).card = 5) := by
    decide
  rw [wordTraceSum, Complex.re_sum]
  have := Finset.single_le_sum (f := fun w : Fin (5 + 5) → Bool =>
    ((List.ofFn fun i => if w i then chaLeeA else chaLeeB).prod.trace).re)
    (fun w _ => word_trace_re_nonneg w) hmem
  refine le_trans ?_ this
  show (1000800160008006400640016 : ℝ) ≤
    ((List.ofFn fun i => if chaLeeWord i then chaLeeA else chaLeeB).prod.trace).re
  rw [chaLeeWord_trace]
  norm_num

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
  intro h
  have h1 := h 3 chaLeeA chaLeeB chaLeeA_posSemidef chaLeeB_posSemidef 5 5
  have h2 := wordTraceSum_chaLee_re
  have hc : ((5 + 5).choose 5 : ℂ) = 252 := by norm_num [Nat.choose]
  rw [wordTraceAverage, hc, chaLee_trace_pow] at h1
  have h3 : (wordTraceSum chaLeeA chaLeeB 5 5 / 252).re = (wordTraceSum chaLeeA chaLeeB 5 5).re / 252 := by
    simp
  rw [h3] at h1
  norm_num at h1
  linarith

end OpenQuantumProblem40

end
