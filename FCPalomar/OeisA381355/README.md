# OEIS A381355: divisibility by the n-th prime (Hanna's conjecture)

Let F(x) be the generating function of OEIS A381353, with F(0) = 1, [x]F(x) = 1 and [x^n] F(x)^prime(n) = 0 for n > 1. Paul D. Hanna conjectured that the coefficients a(n) of x F'(x)/F(x), OEIS A381355, are divisible by prime(n) for every n > 1. The package proves this conjecture.

- Formal Conjectures statement: `OeisA381355.conjecture` in [`FormalConjectures/OEIS/381355.lean`](https://github.com/google-deepmind/formal-conjectures/blob/c46d44096e5ae5cac330a549718bcc8c6dede93b/FormalConjectures/OEIS/381355.lean), copied into `Challenge.lean` with one change for the newer Mathlib: `derivative ℤ series` becomes `derivative series`. Upstream the theorem is `research solved` and links the earlier Lean proof on GitHub.
- Mathematics: conjecture by Paul D. Hanna (OEIS A381355, March 11, 2025); proof by Wentao Li, public in VictorLiwentao/lean-oeis-proofs by October 10, 2026. Later independent proofs: trureturing (issue #23982, October 30, 2026; Lean in pull request #26842, November 5, 2026), H. Ma and W. Zhang (Zenodo 24406600, November 20, 2026) and lefttosolve2/open-math-agents (Lean, pull request #29043, November 28, 2026).
- Lean proof: Wentao Li, with AI assistance (a Cursor agent, recalled as Grok, exact model not recorded; ported to Lean 4.35 with Claude Code, Claude Opus 5.5).
- Local checks: Lean v4.35.0, Mathlib `ccbef15e`; strict build with no warnings; `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`.
