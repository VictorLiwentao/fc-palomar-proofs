/-
Adapted from Constantin Kogler, ckkogler/odlyzko-poonen-lean, commit
e79540e23d591907eed55268f1ada10340d1de69 (https://github.com/ckkogler/odlyzko-poonen-lean), licensed 0BSD. That repository
says its code was written by GPT-6 Astra with Constantin Kogler as responsible maintainer.
Changes: ported to the Lean module system (`module`, `public import`, `@[expose] public section`),
import paths moved under `FCPalomar.Green93`, and updates for Mathlib `ccbef15e`.
-/

module

public import FCPalomar.Green93.OdlyzkoPoonen.Polynomial.MonicDivisorSign
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

/-!
# A nonconstant monic integer polynomial has a monic irreducible divisor

Choose an integer irreducible factor, normalize its sign, and apply Gauss's
lemma. The result is an actual integer divisor with standard rational
irreducibility, ready for the uniform fixed-factor probability bound.
-/

namespace OdlyzkoPoonen
open Polynomial

lemma exists_monic_rational_irreducible_divisor {P : ℤ[X]} (hP : P.Monic)
    (hdegree : 0 < P.natDegree) :
    ∃ J : ℤ[X], J.Monic ∧ Irreducible (J.map (Int.castRingHom ℚ)) ∧ J ∣ P := by
  have hunit : ¬ IsUnit P := by
    intro h
    have he := hP.isUnit_iff.mp h
    simp [he] at hdegree
  obtain ⟨J, hirr, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hunit hP.ne_zero
  rcases monic_or_neg_monic_of_dvd_monic hP hdiv with hJ | hJ
  · exact ⟨J, hJ, irreducible_map_rat_of_dvd_monic hP hdiv hirr, hdiv⟩
  · have hneg : Irreducible (-J) := (Associated.refl J).neg_right.irreducible hirr
    exact ⟨-J, hJ, irreducible_map_rat_of_dvd_monic hP hdiv.neg_left hneg, hdiv.neg_left⟩

end OdlyzkoPoonen
