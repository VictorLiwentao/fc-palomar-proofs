/-
Adapted from Constantin Kogler, ckkogler/odlyzko-poonen-lean, commit
e79540e23d591907eed55268f1ada10340d1de69 (https://github.com/ckkogler/odlyzko-poonen-lean), licensed 0BSD. That repository
says its code was written by GPT-6 Astra with Constantin Kogler as responsible maintainer.
Changes: ported to the Lean module system (`module`, `public import`, `@[expose] public section`),
import paths moved under `FCPalomar.Green93`, and updates for Mathlib `ccbef15e`.
-/

module

public import FCPalomar.Green93.OdlyzkoPoonen.Polynomial.Reduction

@[expose] public section

/-!
# Reduction of monic polynomials preserves degree and reversal

The coefficients of a monic polynomial need not be binary. Its leading one
survives any reduction into a nontrivial ring, so the degree is unchanged and
the degree-based ordinary reversal commutes with reduction.
-/

namespace OdlyzkoPoonen
open Polynomial

lemma monic_reduce_natDegree (r : ℕ) [Nontrivial (ZMod r)] {p : ℤ[X]} (hp : p.Monic) :
    (reducePolynomial r p).natDegree = p.natDegree :=
  hp.natDegree_map (Int.castRingHom (ZMod r))

lemma monic_reduce_reverse (r : ℕ) [Nontrivial (ZMod r)] {p : ℤ[X]} (hp : p.Monic) :
    reducePolynomial r p.reverse = (reducePolynomial r p).reverse := by
  ext k
  simp only [coeff_reducePolynomial, coeff_reverse, monic_reduce_natDegree r hp]

lemma reducePolynomial_dvd (r : ℕ) {a b : ℤ[X]} (hab : a ∣ b) :
    reducePolynomial r a ∣ reducePolynomial r b := by
  obtain ⟨q, hq⟩ := hab
  exact ⟨reducePolynomial r q, by rw [hq, reducePolynomial_mul]⟩

end OdlyzkoPoonen
