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
# Challenge: the Köthe conjecture and its matrix forms are false

Copied verbatim from `FormalConjectures/Wikipedia/Koethe.lean` in google-deepmind/formal-conjectures
as changed by pull request #9378 (commit `cfe0eece`, on top of `e1528c85`) (The Formal Conjectures
Authors, Apache-2.0). Only the imports, attributes, the implications between the forms (they are in
`Solution.lean`) and the unrelated `amitsur_conjecture` are left out.
The `sorry` marks the statement to be proved; it is not a proof.
-/

@[expose] public section

open Ideal TwoSidedIdeal Polynomial

open Matrix

universe u v w

variable {R : Type*}

variable [Ring R]

namespace Koethe

/-- Say a subset `I` of a ring `R` is nilpotent if all its elements are nilpotent. -/
def IsNil {S : Type*} [SetLike S R] (I : S) := ∀ i ∈ I, IsNilpotent i

-- TODO(lezeau): add some basic API and already known results for nil ideals

variable (R) in

/-- The *Kothe Radical* of a ring `R` is the sum of all (two-sided) nil ideals of `R`.
Tags: Kothe Radical, upper nilradical-/
def KotheRadical : TwoSidedIdeal R := sSup {I : TwoSidedIdeal R | IsNil I}

-- This is often denoted `Nil*(R)`

local notation "Nil* " R => KotheRadical R

/-- The Köthe conjecture for rings in universe `u`: in any ring, the sum of two nil left ideals is
nil. -/
def KotheConjectureStatement : Prop :=
  ∀ {R : Type u} [Ring R] (I J : Ideal R), IsNil I → IsNil J → IsNil (I + J)

/-- The form of the Köthe conjecture, for rings in universe `u`, that every nil left ideal is
contained in the Köthe radical. -/
def LeKotheRadicalStatement : Prop :=
  ∀ {R : Type u} [Ring R] {I : Ideal R}, IsNil I → (I : Set R) ⊆ KotheRadical R

open scoped Classical in

/-- The matrix form of the Köthe conjecture, for rings in universe `u` and index types in universe
`v`: for any nil ideal `I` of `R`, the matrix ideal `M_n(I)` is a nil ideal of `M_n(R)`. -/
def GeneralMatrixStatement : Prop :=
  ∀ {R : Type u} [Ring R] {I : TwoSidedIdeal R}, IsNil I →
    ∀ (n : Type v) [Fintype n], IsNil (matrix n I)

/-- The `2 × 2` matrix form of the Köthe conjecture, for rings in universe `u`: for any nil ideal
`I` of `R`, the matrix ideal `M_2(I)` is a nil ideal of `M_2(R)`. -/
def TwoByTwoMatrixStatement : Prop :=
  ∀ {R : Type u} [Ring R] {I : TwoSidedIdeal R}, IsNil I → IsNil (matrix (Fin 2) I)

open scoped Classical in

/-- The form of the Köthe conjecture, for rings in universe `u` and index types in universe `v`,
that the Köthe radical of `M_n(R)` is the ideal `M_n(Nil*(R))`. -/
def MatrixOverKotheRadicalStatement : Prop :=
  ∀ {R : Type u} [Ring R] (n : Type v) [Fintype n], matrix n (Nil* R) = Nil* (Matrix n n R)

/-- The **Köthe conjecture**: in any ring, the sum of two nil left ideals is nil.

This is false. Adamczewski, Böhmler and Marczinzik [ABM26] construct, over any countable field
$F$, a nil algebra $N$ such that the two column ideals of $M_2(N)$ are nil left ideals of
$M_2(F1 + N)$ whose sum is not nil. Greenfeld, King and Vendramin [GKV26] give an independent
counterexample. -/
theorem KotheConjecture : ¬ KotheConjectureStatement.{u} := by
  sorry

/-- The **Köthe conjecture**: every nil left ideal is contained in the Köthe radical.

This is false, since it implies `KotheConjectureStatement`
(`KotherConjecture.variants.KotheConjecture_of_le_KotherRadical`). -/
theorem KotherConjecture.variants.le_KotherRadical : ¬ LeKotheRadicalStatement.{u} := by
  sorry

/-- The **Köthe conjecture**: for any nil ideal `I` of `R`, the matrix ideal `M_n(I)` is a nil ideal
of the matrix ring `M_n(R)`.

This is false. Adamczewski [Ad26] gives a Lean 4 disproof of this statement, found by a
pre-release version of GPT-6 Astra in an Epoch AI evaluation run. It gives a nil ideal `I` of an
algebra over $\overline{\mathbb{F}_2}$ and a $2 \times 2$ matrix with entries in `I` that is not
nilpotent. -/
theorem KotherConjecture.variants.general_matrix : ¬ GeneralMatrixStatement.{u, v} := by
  sorry

/-- The **Köthe conjecture**: for any nil ideal `I` of `R`, the matrix ideal `M_2(I)` is a nil ideal
of the matrix ring `M_2(R)`.

This is false: the counterexamples of [Ad26] and [ABM26] are $2 \times 2$ matrices. -/
theorem KotherConjecture.variants.two_by_two_matrix : ¬ TwoByTwoMatrixStatement.{u} := by
  sorry

/-- The **Köthe conjecture**: for any finite index type `n`, the Köthe radical of the matrix
ring `M_n(R)` is the ideal `M_n(Nil*(R))` of matrices with entries in the Köthe radical of `R`.

This is false, since it implies `GeneralMatrixStatement`
(`KotherConjecture.variants.general_matrix_of_matrixOver_KotherRadical`). -/
theorem KotherConjecture.variants.matrixOver_KotherRadical :
    ¬ MatrixOverKotheRadicalStatement.{u, v} := by
  sorry

end Koethe

end
