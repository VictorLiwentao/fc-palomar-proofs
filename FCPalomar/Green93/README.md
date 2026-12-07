# Ben Green's Open Problem 93: the Odlyzko–Poonen conjecture (Kogler)

The probability that $1 + a_1 x + \cdots + a_{n-1} x^{n-1} + x^n$ is irreducible, for independent uniform $a_i \in \{0, 1\}$, tends to $1$.

- Formal Conjectures statement: `Green93.green_93` in [`FormalConjectures/GreensOpenProblems/93.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/GreensOpenProblems/93.lean) (copied verbatim into `Challenge.lean`).
- Mathematics: C. Kogler, *The Odlyzko–Poonen conjecture on irreducibility of random polynomials*, [arXiv:2609.26771](https://arxiv.org/abs/2609.26771), Theorem 1.1.
- Lean proof: Kogler's formalization [ckkogler/odlyzko-poonen-lean](https://github.com/ckkogler/odlyzko-poonen-lean) at `e79540e23d591907eed55268f1ada10340d1de69` (0BSD; its README says GPT-6 Astra wrote the code, with Kogler as responsible maintainer). The import closure of `OdlyzkoPoonen.MainResults` (181 files) is vendored in `OdlyzkoPoonen/`, ported to the Lean module system and to this Mathlib.
- Bridge: `Solution.lean` shows `irreducibleProb 1 (m + 1)` equals Kogler's `binaryProbability m` of irreducibility over $\mathbb{Q}$: vectors with nonzero constant term correspond to Kogler's internal bits, and Gauss's lemma identifies irreducibility over $\mathbb{Z}$ and $\mathbb{Q}$ for these monic polynomials. Written by Claude Code (Claude Opus 5.5) under the direction of Wentao Li, the maintainer.
- Local checks: Lean v4.35.0, Mathlib `ccbef15e`; strict build with no warnings; `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`.
