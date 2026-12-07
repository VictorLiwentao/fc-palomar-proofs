# Lean proofs of Formal Conjectures statements, packaged for Palomar

This repository holds 79 independent [Palomar](https://palomar-registry.org/) packages.
Each package proves statements from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
or statements proposed for it, in Lean 4 with Mathlib. The mathematics in every package is due to
the authors cited in its `formalization.yaml` and `README.md`. Unless a package's `README.md` says
otherwise, its Lean proof is by Wentao Li, written with AI assistance (Claude Code, Claude Opus
5.5; for `OeisA381355`, also a Cursor agent). These packages port a Lean proof by other authors:

- `FCPalomar/KotheMatrix`: the counterexample is Tom Adamczewski's Lean proof ([tadamcz/koethe](https://github.com/tadamcz/koethe)), written by a pre-release version of GPT-6 Astra in an Epoch AI evaluation run. This package contributes the port from Lean v4.28.0 to v4.35.0 and the link to the five Formal Conjectures forms through Krempa's implications, whose Lean proofs are from Formal Conjectures.
- `FCPalomar/Green93`: the proof is Constantin Kogler's Lean library ([ckkogler/odlyzko-poonen-lean](https://github.com/ckkogler/odlyzko-poonen-lean) at `e79540e23d591907eed55268f1ada10340d1de69`), whose README says GPT-6 Astra wrote the code. This package contributes the port to the Lean module system and Mathlib `ccbef15e`, and the bridge in `Solution.lean` from Kogler's statement to the Formal Conjectures statement.
- `FCPalomar/Green77Heilbronn`: the construction is OpenAI's Lean proof ([openai/math](https://github.com/openai/math) at `adc7f1241b42e322a6451854ab7e4b4c146bf78a`, `lean/OAI/Geometry/HeilbronnTriangle`). This package contributes the port to the Lean module system, Lean v4.35.0 and Mathlib `ccbef15e`, and the bridge in `Solution.lean` to the Formal Conjectures statement.
- `FCPalomar/OQP15GurvitsBarnum`: the separable ball is Antony Lewis's Lean proof ([cmbant/ppt-gme-three-qubit](https://github.com/cmbant/ppt-gme-three-qubit) at `256839d8edb9d5acd10131a3b71460b9986c3f87`). This package contributes the traceless strengthening and the bridge in `Solution.lean` to the Formal Conjectures statement.
- `FCPalomar/OQP40GoldenThompson`: the inequality is the Lean proof of [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean) at `d24183892a69db8c643952f7d335601c241eb883`. This package contributes the port to Lean v4.35.0 and Mathlib `ccbef15e` and the bridge in `Solution.lean` to the Formal Conjectures statement.

## Layout

The repository root is one Lean project (Lean `v4.35.0`, Mathlib `ccbef15e`). Each package is a
folder `FCPalomar/<ID>/` with:

- `Challenge.lean`: the statement, with `sorry`. It imports only Mathlib.
- `Solution.lean`: the same declarations with proofs.
- `comparator.json`: the declarations that `lake comparator` checks.
- `formalization.yaml`: sources, authorship, automation and review metadata.
- `README.md`: a short description of the package.

Each package is a separate Palomar submission. Its Comparator path is
`FCPalomar/<ID>/comparator.json` and its metadata path is `FCPalomar/<ID>/formalization.yaml`.
The selected project is the repository root.

| Package | Result | Theorems |
| --- | --- | --- |
| [`A000262`](FCPalomar/A000262/README.md) | OEIS A000262 and A082579: Bala's Theorem 1 (periodicity modulo every k) | 3 |
| [`A000350`](FCPalomar/A000350/README.md) | OEIS A000350: Fibonacci numbers whose binary expansion ends with their index (Stephan's conjecture, Alekseyev 2009) | 1 |
| [`A001006`](FCPalomar/A001006/README.md) | OEIS A001006: Motzkin numbers at p − 2 modulo p (Batalov's conjecture; Burns, Kohen) | 1 |
| [`A002454`](FCPalomar/A002454/README.md) | OEIS A002454: the odd-order permanent identity (She–Sun–Xia) | 1 |
| [`A014442`](FCPalomar/A014442/README.md) | OEIS A014442: each Pythagorean prime p is the largest prime factor of n^2+1 for exactly two n <= p (Kaltman's conjecture) | 1 |
| [`A053175`](FCPalomar/A053175/README.md) | OEIS A053175: Hankel determinants of the Catalan–Larcombe–French numbers | 1 |
| [`A088041`](FCPalomar/A088041/README.md) | OEIS A088041: the least k > 1 with k^4 − 1 divisible by an n-th power (Israel 2019) | 2 |
| [`A101368`](FCPalomar/A101368/README.md) | OEIS A101368: pairs with i \| 1+j+j^2 and j \| 1+i+i^2 (Stephan's g.f., Alekseyev 2006) | 1 |
| [`A113052`](FCPalomar/A113052/README.md) | OEIS A113052 and A113047: Fuss–Catalan numbers modulo p (Barry's conjecture, Israel 2018) | 2 |
| [`A158110`](FCPalomar/A158110/README.md) | OEIS A158110: exp(Σ q^(n^m) x^n/n) has integer coefficients (Hanna's conjecture, Fried 2025) | 1 |
| [`A173774`](FCPalomar/A173774/README.md) | OEIS A173774: Sun's integrality conjecture (Andersen 2010) | 1 |
| [`A190940`](FCPalomar/A190940/README.md) | OEIS A190940: lcm of partial sums of compositions (Oudra's conjecture, Alekseyev 2024) | 1 |
| [`A265100`](FCPalomar/A265100/README.md) | OEIS A265100: Catalan numbers divisible by 3 and block numbers (Jeffery's Conjectures 5, 1, 2, 3) | 4 |
| [`A289682`](FCPalomar/A289682/README.md) | OEIS A289682: Catalan numbers at 2^n − 1 and 2^n modulo 16 (Israel's conjecture) | 1 |
| [`A299754`](FCPalomar/A299754/README.md) | OEIS A299754: sums of p complex p-th roots of unity (Israel's formula, Alekseyev 2018) | 1 |
| [`A368630`](FCPalomar/A368630/README.md) | OEIS A368630: three congruences (Hanna's conjectures) | 4 |
| [`A389535`](FCPalomar/A389535/README.md) | OEIS A389535: Hanna's formula (7), A(x)^5 ≡ A(x^5) (mod 5) | 2 |
| [`A395839`](FCPalomar/A395839/README.md) | OEIS A395839: parity and residues mod 3 of 10C(x)^2 − C(x) (Hanna's conjectures) | 2 |
| [`A396804`](FCPalomar/A396804/README.md) | OEIS A396804: a(n) mod 5 is never 3 (Hanna's conjecture) | 2 |
| [`A396843`](FCPalomar/A396843/README.md) | OEIS A396843: integral construction and oddness (Hanna's conjecture) | 2 |
| [`BellPeriod`](FCPalomar/BellPeriod/README.md) | Bell numbers modulo a prime are periodic with period (p^p−1)/(p−1) (Touchard, Hall) | 6 |
| [`BurningPath`](FCPalomar/BurningPath/README.md) | The burning number of a path | 1 |
| [`CooksonHills`](FCPalomar/CooksonHills/README.md) | Cookson Hills series: convergence from the Flint Hills series | 1 |
| [`DiracJoin`](FCPalomar/DiracJoin/README.md) | Dirac's joins of odd cycles: Erdős Problems 917 (Dirac, Erdős 3 \| k) and 1032 (Dirac 6-critical) | 3 |
| [`Erdos1009`](FCPalomar/Erdos1009/README.md) | Erdős Problem 1009: Sauer's example | 1 |
| [`Erdos1111`](FCPalomar/Erdos1111/README.md) | Erdős Problem 1111: Wagon's bound | 1 |
| [`Erdos1186`](FCPalomar/Erdos1186/README.md) | Erdős Problem 1186: bounds on the density of monochromatic progressions | 2 |
| [`Erdos151`](FCPalomar/Erdos151/README.md) | Erdős Problem 151: the triangle-free case and the square-root bound | 2 |
| [`Erdos494`](FCPalomar/Erdos494/README.md) | Erdős Problem 494: Selfridge–Straus, A is determined by its k-sums when \|A\| has a prime factor p > k, and when k = 4, \|A\| > 12 | 2 |
| [`Erdos500`](FCPalomar/Erdos500/README.md) | Erdős Problem 500: Turán's lower bound ex₃(n, K₄³) >= (5/9 − o(1)) C(n,3) | 1 |
| [`Erdos506`](FCPalomar/Erdos506/README.md) | Erdős Problem 506: Segre's eight points determining fewer than C(7,2) circles | 1 |
| [`Erdos626`](FCPalomar/Erdos626/README.md) | Erdős Problem 626: Erdős's upper bound g_k(n) <= 2 log n / log(k−2) + 1 | 1 |
| [`Erdos712`](FCPalomar/Erdos712/README.md) | Erdős Problem 712, graph case: Turán's density limit | 2 |
| [`Erdos766`](FCPalomar/Erdos766/README.md) | Erdős Problem 766: the Dirac–Erdős bound | 1 |
| [`Erdos934h1`](FCPalomar/Erdos934h1/README.md) | Erdős Problem 934: h_1(d) = d + 1 for d ≠ 2 | 1 |
| [`Erdos983`](FCPalomar/Erdos983/README.md) | Erdős Problem 983: the Erdős–Straus upper bound f(π(n)+1, n) <= 2π(√n)+1 | 1 |
| [`GowersLongPow`](FCPalomar/GowersLongPow/README.md) | Gowers–Long: F(n) = n^α implies F(m) >= m^β eventually for β < α | 1 |
| [`GowersLongSquare`](FCPalomar/GowersLongSquare/README.md) | Gowers–Long: F(n) ≥ n^{3/2} when n is a perfect square | 1 |
| [`Green77Heilbronn`](FCPalomar/Green77Heilbronn/README.md) | Ben Green's Open Problem 77: no almost n^(-2) Heilbronn bound (OpenAI) | 1 |
| [`Green93`](FCPalomar/Green93/README.md) | Ben Green's Open Problem 93: the Odlyzko–Poonen conjecture (Kogler) | 1 |
| [`Kolberg`](FCPalomar/Kolberg/README.md) | Kolberg's theorem: the partition function takes each parity infinitely often | 1 |
| [`KotheMatrix`](FCPalomar/KotheMatrix/README.md) | The Köthe conjecture is false, in Köthe's form and in Krempa's matrix forms | 5 |
| [`MeynielTree`](FCPalomar/MeynielTree/README.md) | Meyniel's conjecture for trees: trees are cop-win | 1 |
| [`MosN8`](FCPalomar/MosN8/README.md) | McCarthy–Osburn–Straub Conjecture 1.3 for σ₈, with a shifted companion | 2 |
| [`OQP15GurvitsBarnum`](FCPalomar/OQP15GurvitsBarnum/README.md) | Open Quantum Problem 15: the Gurvits–Barnum purity criterion | 1 |
| [`OQP40ChaLee`](FCPalomar/OQP40ChaLee/README.md) | Open Quantum Problem 40: the upper bound of the refined BMV conjecture fails (Cha and Lee) | 1 |
| [`OQP40GoldenThompson`](FCPalomar/OQP40GoldenThompson/README.md) | Open Quantum Problem 40: the Golden–Thompson inequality (atlas-lean) | 1 |
| [`OeisA000464`](FCPalomar/OeisA000464/README.md) | OEIS A000464: Bala's conjectures for sin x / cos 2x; conjecture 1) refuted and corrected, with the period λ(k) | 17 |
| [`OeisA002439`](FCPalomar/OeisA002439/README.md) | OEIS A002439: Bala's conjectures 3)–5) and the formula mod 1152; conjecture 6) refuted, with its exact range | 14 |
| [`OeisA003024`](FCPalomar/OeisA003024/README.md) | OEIS A003024 and A188457: Bala's exp-integrality conjectures, with Gauss congruences for every q | 4 |
| [`OeisA012780`](FCPalomar/OeisA012780/README.md) | OEIS A012780: Bala's periodicity conjecture for arcsin(tan x) | 5 |
| [`OeisA181076`](FCPalomar/OeisA181076/README.md) | OEIS A183128, A183129 and four siblings: Hanna's binomial-power exponential conjectures | 13 |
| [`OeisA181316`](FCPalomar/OeisA181316/README.md) | OEIS A181316 and A180606: Hanna's q-integer power conjecture, with the sharp form | 7 |
| [`OeisA258377`](FCPalomar/OeisA258377/README.md) | OEIS A258377–A258381: Bala's 2-adic periodicity for the type-B series | 18 |
| [`OeisA291897`](FCPalomar/OeisA291897/README.md) | OEIS A291897 and A292911: Shevelev's divisibility conjectures for Euler polynomials | 7 |
| [`OeisA292877`](FCPalomar/OeisA292877/README.md) | Hanna's parity conjectures for eight power-series entries (OEIS A292877 family) | 31 |
| [`OeisA317345`](FCPalomar/OeisA317345/README.md) | OEIS A317345: Hanna's mod-10 periodicity, with a general p-adic theorem | 5 |
| [`OeisA318008`](FCPalomar/OeisA318008/README.md) | OEIS A318008: the parity of the compositional square root (Hanna's conjecture) | 6 |
| [`OeisA326097`](FCPalomar/OeisA326097/README.md) | OEIS A326097: the parity of a(k) (Hanna's conjecture) | 4 |
| [`OeisA333472`](FCPalomar/OeisA333472/README.md) | OEIS A333472: Bala's p^(2k) supercongruences for a(r,s;n), every r ≥ 1 and s ∈ ℤ | 2 |
| [`OeisA339946`](FCPalomar/OeisA339946/README.md) | OEIS A339946 and A361717: Bala's prime-level supercongruences | 5 |
| [`OeisA340882`](FCPalomar/OeisA340882/README.md) | OEIS A340882 and A340883: Bala's pre-period conjectures are false; the exact pre-period | 11 |
| [`OeisA352651`](FCPalomar/OeisA352651/README.md) | OEIS A352651, N ≤ −1: integrality of Bala's u_N | 2 |
| [`OeisA357559`](FCPalomar/OeisA357559/README.md) | OEIS A357559: Bala's divisibility conjectures for k^m-weighted Apéry sums (m = 2, 3) | 7 |
| [`OeisA363985`](FCPalomar/OeisA363985/README.md) | OEIS A363985 and siblings: Bala's p^(3r) supercongruences for u_m, every integer m | 5 |
| [`OeisA364111`](FCPalomar/OeisA364111/README.md) | OEIS A364111: Bala's p^(3r) supercongruences | 2 |
| [`OeisA371710`](FCPalomar/OeisA371710/README.md) | OEIS A371710: Hanna's mod-3 pattern | 5 |
| [`OeisA372211`](FCPalomar/OeisA372211/README.md) | OEIS A372211–A372213 and A351859: Bala's p^(3k) towers for [x^(rN)] f^(sN) | 12 |
| [`OeisA376465`](FCPalomar/OeisA376465/README.md) | OEIS A376465: Bala's p^(3r) tower holds and the shifted tower fails | 2 |
| [`OeisA381355`](FCPalomar/OeisA381355/README.md) | OEIS A381355: divisibility by the n-th prime (Hanna's conjecture) | 1 |
| [`OeisDisproofs`](FCPalomar/OeisDisproofs/README.md) | Counterexamples to three OEIS congruence conjectures of Peter Bala (A333564, A034171, A298799) | 4 |
| [`OhbaERT`](FCPalomar/OhbaERT/README.md) | Erdős–Rubin–Taylor: complete multipartite graphs with parts of size 2 are k-choosable | 1 |
| [`OneTwoThree`](FCPalomar/OneTwoThree/README.md) | The 1-2-3 conjecture with weights 1..5 (Kalkowski–Karoński–Pfender) | 2 |
| [`Reconstruction`](FCPalomar/Reconstruction/README.md) | Graph reconstruction: disconnected graphs (Kelly) and the Lovász and Müller edge bounds | 3 |
| [`SauerSpencer`](FCPalomar/SauerSpencer/README.md) | The Sauer–Spencer packing theorem | 1 |
| [`SidorenkoEvenCycle`](FCPalomar/SidorenkoEvenCycle/README.md) | Sidorenko's inequality for even cycles | 1 |
| [`SunDet`](FCPalomar/SunDet/README.md) | Sun's determinants det[(i−j)^m + δ_ij] for m = 1, 2, 3 | 3 |
| [`TxGraffiti2`](FCPalomar/TxGraffiti2/README.md) | TxGraffiti Conjecture 2 is false (Fischer's counterexample) | 1 |
| [`WOWII291`](FCPalomar/WOWII291/README.md) | WOWII Conjecture 291 is false (a 12-vertex counterexample) | 1 |

## Build

```text
lake exe cache get
lake build
```

`lake build` builds every Challenge and Solution module. Every Solution theorem uses only
`propext`, `Classical.choice` and `Quot.sound`.

## Licence

Apache License 2.0, see `LICENSE`. Statements and definitions copied from Formal Conjectures are
also under Apache-2.0 (The Formal Conjectures Authors). Eight packages include code from other
authors:

- `FCPalomar/GowersLongPow` contains code adapted from Daniel Puri under the MIT licence; the MIT notice is kept in `Solution.lean`.
- `FCPalomar/Erdos494` contains lemmas adapted from Linmiao Xu (linrock/math-proofs, Apache-2.0); the copyright line is kept in `Solution.lean`.
- `FCPalomar/BellPeriod` contains Touchard's congruence adapted from karlesmarin/formalizations (Apache-2.0), whose file lists Carles Marín and Claude (AI assistant) as authors; the copyright line is kept in `Solution.lean`.
- `FCPalomar/KotheMatrix` contains Tom Adamczewski's proof from tadamcz/koethe (Apache-2.0, Copyright 2026 Tom Adamczewski / Epoch AI), ported to Lean v4.35; the copyright line is kept in `Solution.lean`.
- `FCPalomar/Green93` contains Constantin Kogler's library from ckkogler/odlyzko-poonen-lean (0BSD) in `OdlyzkoPoonen/`; each file keeps a header that names the source commit.
- `FCPalomar/Green77Heilbronn` contains OpenAI's Heilbronn triangle library from openai/math (Apache-2.0) in `OAI/`; each file keeps a header that names the source commit.
- `FCPalomar/OQP15GurvitsBarnum` contains Antony Lewis's Gurvits–Barnum separable-ball proof from cmbant/ppt-gme-three-qubit (MIT) in `GurvitsBarnum/` and `FormalResearch/`; each file keeps the MIT notice and names the source commit.
- `FCPalomar/OQP40GoldenThompson` contains the Golden–Thompson proof of facebookresearch/atlas-lean (Copyright Meta Platforms, Inc. and affiliates; Apache-2.0, with a notice that the codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models) in `Atlas/`; each file keeps its copyright header, the notice and the source commit.
