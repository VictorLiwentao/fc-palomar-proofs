/-
Adapted from Constantin Kogler, ckkogler/odlyzko-poonen-lean, commit
e79540e23d591907eed55268f1ada10340d1de69 (https://github.com/ckkogler/odlyzko-poonen-lean), licensed 0BSD. That repository
says its code was written by GPT-6 Astra with Constantin Kogler as responsible maintainer.
Changes: ported to the Lean module system (`module`, `public import`, `@[expose] public section`),
import paths moved under `FCPalomar.Green93`, and updates for Mathlib `ccbef15e`.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Tactic

@[expose] public section

/-!
# A divisor determines the missing low coefficients

Two multiples of a nonzero polynomial that agree in all degrees at or above
the divisor's degree agree everywhere. Their difference would otherwise be a
nonzero multiple of smaller degree. No bound on the low coefficients is used.
-/

namespace OdlyzkoPoonen
open Polynomial

lemma eq_of_dvd_of_high_coefficients_eq {R : Type*} [CommRing R] [IsDomain R]
    {J P Q : R[X]} (hJ : J ≠ 0) (hP : J ∣ P) (hQ : J ∣ Q)
    (hcoeff : ∀ i, J.natDegree ≤ i → P.coeff i = Q.coeff i) : P = Q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_dvd_of_degree_lt (dvd_sub hP hQ)
  rw [degree_eq_natDegree hJ, degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_sub, hcoeff i hi, sub_self]

end OdlyzkoPoonen
