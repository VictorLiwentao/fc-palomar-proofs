# Open Quantum Problem 40: the upper bound of the refined BMV conjecture fails (Cha and Lee)

There are 3x3 positive semidefinite complex matrices A, B with tr(A^5 B^5) < p_55(A, B), where p_nm(A, B) is the average trace of the words with n letters A and m letters B. This disproves the upper bound of Hägele's refinement of the Bessis-Moussa-Villani conjecture (Open Quantum Problem 40), using the one-parameter family of Cha and Lee.

- Statement: `OpenQuantumProblem40.refined_bmv.parts.upper`, written for this package from the source. The same declarations are proposed for Formal Conjectures as `FormalConjectures/OpenQuantumProblems/40.lean`, which does not exist upstream yet (google-deepmind/formal-conjectures#9355).
- Mathematics: H. Cha and J. Lee, One-parameter counterexamples to the refined Bessis-Moussa-Villani conjecture, arXiv:2603.19927 (2026), §II and Corollary 2. The problem is due to D. Hägele (Open Quantum Problems, Problem 40).
- Lean proof: written by Claude Code (Claude Opus 5.5) under the direction of Wentao Li, the author and maintainer.
- Local checks: Lean v4.35.0, Mathlib `ccbef15e`; strict build with no warnings; `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`.
