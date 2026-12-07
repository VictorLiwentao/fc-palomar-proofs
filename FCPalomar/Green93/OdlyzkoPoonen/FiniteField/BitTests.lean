/-
Adapted from Constantin Kogler, ckkogler/odlyzko-poonen-lean, commit
e79540e23d591907eed55268f1ada10340d1de69 (https://github.com/ckkogler/odlyzko-poonen-lean), licensed 0BSD. That repository
says its code was written by GPT-6 Astra with Constantin Kogler as responsible maintainer.
Changes: ported to the Lean module system (`module`, `public import`, `@[expose] public section`),
import paths moved under `FCPalomar.Green93`, and updates for Mathlib `ccbef15e`.
-/

module

public import FCPalomar.Green93.OdlyzkoPoonen.FiniteField.Bits

@[expose] public section

/-! # Zero and one tests for Boolean coefficients -/

namespace OdlyzkoPoonen

lemma bitToF2_eq_zero_iff (b : Bool) : bitToF2 b = 0 ↔ b = false := by
  cases b <;> simp [bitToF2]

lemma bitToF2_eq_one_iff (b : Bool) : bitToF2 b = 1 ↔ b = true := by
  cases b <;> simp [bitToF2]

end OdlyzkoPoonen
