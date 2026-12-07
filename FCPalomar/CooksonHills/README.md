# Cookson Hills series: convergence from the Flint Hills series

If the Flint Hills series sum csc(n)^2/n^3 converges, then the Cookson Hills series sum sec(n)^2/n^3 converges, by comparison with the even-indexed Flint Hills terms: sec^2(m)/m^3 <= 32 csc^2(2m)/(2m)^3.

- Formal Conjectures statements: the hypothesis is `flint_hills_series_converges` and the conclusion is `cookson_hills_series_converges` in [`FormalConjectures/Wikipedia/FlintCooksonHills.lean`](https://github.com/google-deepmind/formal-conjectures/blob/691719db2653905d5fa0775408370fb058e4c59f/FormalConjectures/Wikipedia/FlintCooksonHills.lean), both copied verbatim into `Challenge.lean`. It is meant as a conditional formal proof of `cookson_hills_series_converges` assuming `flint_hills_series_converges`.
- Mathematics: the comparison of the Cookson Hills series with the even-indexed Flint Hills terms, as described on MathWorld (Cookson Hills Series) and formalized independently by R. M. Casper (Mattie/math, FlintCooksonHills, 2026). Convergence of the Flint Hills series follows from OpenAI's proof that the irrationality exponent of pi is 2 and Meiburg's criterion.
- Lean proof: written by Claude Code (Claude Opus 5.5) under the direction of Wentao Li, the author and maintainer.
- Local checks: Lean v4.35.0, Mathlib `ccbef15e`; strict build with no warnings; `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`.
