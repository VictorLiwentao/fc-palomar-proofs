/-
Adapted from Constantin Kogler, ckkogler/odlyzko-poonen-lean, commit
e79540e23d591907eed55268f1ada10340d1de69 (https://github.com/ckkogler/odlyzko-poonen-lean), licensed 0BSD. That repository
says its code was written by GPT-6 Astra with Constantin Kogler as responsible maintainer.
Changes: ported to the Lean module system (`module`, `public import`, `@[expose] public section`),
import paths moved under `FCPalomar.Green93`, and updates for Mathlib `ccbef15e`.
-/

module

public import FCPalomar.Green93.OdlyzkoPoonen.Polynomial.ReciprocalDivisorReduction
public import FCPalomar.Green93.OdlyzkoPoonen.FiniteField.ReciprocalProbability

@[expose] public section

/-!
# Probability of a large reciprocal integer divisor

Every monic reciprocal integer divisor contributes its full degree to the
finite-field gcd after reduction. The gcd probability bound therefore also
controls the existence of any such divisor above a degree threshold. This
is the large-divisor input in the reciprocal-factor argument.
-/

namespace OdlyzkoPoonen
open Polynomial

/-- A monic reciprocal integer divisor of degree at least `L`. -/
def HasLargeReciprocalIntegerDivisor (L : ℕ) (p : ℤ[X]) : Prop :=
  ∃ J : ℤ[X], J.Monic ∧ J ∣ p ∧ J.reverse = J ∧ L ≤ J.natDegree

lemma HasBinaryEndpoints.gcd_degree_of_large_reciprocal_divisor {n L : ℕ} {p : ℤ[X]}
    (hp : HasBinaryEndpoints n p) (h : HasLargeReciprocalIntegerDivisor L p) :
    L ≤ (GCDMonoid.gcd (reducePolynomial 2 p) (reducePolynomial 2 p).reverse).natDegree := by
  obtain ⟨J, hJ, hdvd, hrec, hL⟩ := h
  exact hL.trans (hp.reciprocal_divisor_degree_le_gcd hJ hdvd hrec)

lemma binaryProbability_large_reciprocal_divisor_le {n : ℕ} (hn : 1 ≤ n) (L : ℕ) :
    binaryProbability (n - 1) (HasLargeReciprocalIntegerDivisor L) ≤
      6 * (2 : ℝ) ^ (-(L : ℝ) / 2) := by
  calc
    _ ≤ binaryProbability (n - 1) (fun p ↦
        L ≤ (GCDMonoid.gcd (reducePolynomial 2 p) (reducePolynomial 2 p).reverse).natDegree) := by
      apply uniformProbability_mono
      intro w hw
      have hp := wordPolynomial_endpoints w
      rw [Nat.sub_add_cancel hn] at hp
      exact hp.gcd_degree_of_large_reciprocal_divisor hw
    _ ≤ _ := reciprocal_gcd_probability hn L

end OdlyzkoPoonen
