# Prime coverings and the number of survivors

Rahil Banthia · 21 December 2026 · [Version 0.3.0](https://github.com/anotb/erdos-687-log-gain/releases/tag/v0.3.0)

For each prime, choose a remainder and cross out every integer with that remainder. How many integers must stay on the board, even when the choices work together?

## Uniform lower bounds

Write $W_y$ for the smallest possible number left between $0$ and $y$, inclusive, using the primes up to $\sqrt{y/\log y}$. Our [quantitative proof](survivors/quantitative/paper/rate.pdf) gives

$$W_y \gg \frac{y(\log\log y)^2}{(\log y)^2}.$$

This improves the lower estimate in [Banks, Ford and Tao, (1.12)](https://arxiv.org/pdf/1908.08613#page=5) by a factor of order $\log\log y$. It addresses the lower side of [their first question in §1.7](https://arxiv.org/pdf/1908.08613#page=8). We also count survivors when the primes can be arbitrarily large and only their number is limited.

| Proof | What it adds | Read and check |
| --- | --- | --- |
| Quantitative | The displayed bound, a cutoff beyond the square root and a count for any set of at most $k$ primes. | [Paper](survivors/quantitative/paper/rate.pdf) · [Lean 4.34.1](survivors/quantitative/Solution.lean) · [Build](survivors/quantitative/README.md) |
| Direct | The ratio $W_y(\log y)^2/(y\log\log y)$ tends to infinity. This proof avoids the extra Dirichlet nonvanishing input. | [Paper](survivors/direct/paper/survivors.pdf) · [Lean 4.35.0-rc2](survivors/direct/IntervalSieve/Main.lean) · [Build](survivors/direct/README.md) |

The quantitative argument combines estimates from [xiao-qiu-qiu’s December 15 proof](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/releases/tag/v2.0.0) with [OpenAI’s Dirichlet theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean). The earlier result already gives the length scale for complete coverings. The direct argument keeps whole groups of primes in [Hoonseok Yoon’s sieve](https://doi.org/10.5281/zenodo.25373124). We make no claim of priority.

**Erdős 687(iii) remains open.** The question asks for $Y(x)=O_\varepsilon(x^{1+\varepsilon})$ for every $\varepsilon>0$. Neither proof reaches a fixed exponent below two.

[Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000097&version=1) records the quantitative count and seven related statements. [Formal Conjectures PR #11070](https://github.com/google-deepmind/formal-conjectures/pull/11070) adds the stronger bounds for Erdős #687 and #970. The December 4 results keep their original links below.

Rahil Banthia directed the work. OpenAI GPT 6.3 Astra developed the two new arguments and Lean proofs. Gemini 4 Neon reviewed the manuscripts. Each project includes its own attribution and licensing information. See [citation metadata](CITATION.cff).

## December 4 result · [Version 0.2.1](https://github.com/anotb/erdos-687-log-gain/releases/tag/v0.2.1)

Choose one residue class modulo each prime up to $x$. How long an interval can their union cover? Writing $Y(x)$ for the greatest possible length, we prove

$$Y(x)\ll \frac{x^2}{(\log x)^{2+1/8}}.$$

We also prove a bound for the maximal Jacobsthal function $h(k)$: for each positive modulus with at most $k$ distinct prime factors, every interval of length $h(k)$ contains an integer coprime to that modulus.

$$h(k)\ll\frac{k^2}{(\log k)^{1/8}}.$$

Previously, [OpenAI](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf) proved $h(k)\ll k^2/(\log\log 3k)^2$, from which [H. J. van Veen](https://github.com/30k30/scholia/tree/b072c89c3edac06521868e32cc15b2bc91bd8533/erdos-687) deduced $Y(x)\ll x^2/((\log x)^2(\log\log x)^2)$ via the Chinese remainder theorem (and formalized $Y(x)=o(x^2)$ in Lean). Our transfer replaces the iterated-logarithm factor in both bounds with a fixed power of $\log$. The order of growth asked for in [Erdős problem 687](https://github.com/google-deepmind/formal-conjectures/blob/8f228f29e9b56002251133eb417e1e2019265d63/FormalConjectures/ErdosProblems/687.lean) remains open.

### Proof

Our transfer argument extends a sieve cutoff from $z$ to $z(\log z)^{1/16}$ while controlling the loss from each additional residue class. The total loss is smaller than the initial survivor count, leaving an uncovered integer at the larger cutoff for every choice of classes.

An exact evaluation of the fourth loss term, a tighter cost-mass estimate, and a rebalanced error budget give the logarithmic saving of $1/8$. A second transfer carries the saving from primorials to arbitrary moduli with at most $k$ prime factors.

The proof starts from [OpenAI's quantitative survivor theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf) (Theorem 1.2). It uses the [progression estimate of Banks, Ford and Tao](https://doi.org/10.1007/s00222-023-01199-0) (§2.3) in the paper and [Arend Mellendijk's adjustable Selberg sieve](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/BrunTitchmarsh.lean) in Lean.

### Read and verify

- **[note.pdf](note.pdf)** ([LaTeX source](note.tex)): the research note proving both bounds and relating the covering problem to gaps between integers coprime to a primorial.
- **[constants.md](constants.md)** and `python verify_constants.py`: exact rational arithmetic checks and symbolic evaluation of the first four loss terms.
- **Lean 4.34.1 proofs** ([Covering theorem](lean434/ExplicitUnrestricted.lean) · [Jacobsthal theorem](lean434/GeneralKExact.lean) · [Reproduce](lean434/README.md)): complete proofs from the pinned libraries.
- **[Palomar package](https://github.com/anotb/erdos-687-palomar)** ([PALOMAR-2026-12-04-000091](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000091)): the Lean v4.35.0-rc2 port registered on Palomar, with a Mathlib-only challenge file checked by `lake comparator`.
- **Formal Conjectures** ([`erdos_687.variants.logarithmic_gain`](https://github.com/google-deepmind/formal-conjectures/blob/1395422585c3a28bde1474d7229bac59fa253b0c/FormalConjectures/ErdosProblems/687.lean#L204-L211) · [`erdos_970.variants.logarithmic_gain`](https://github.com/google-deepmind/formal-conjectures/blob/1395422585c3a28bde1474d7229bac59fa253b0c/FormalConjectures/ErdosProblems/970.lean#L77-L85)): both bounds recorded in Google DeepMind's repository, with the formal proof linked to the Palomar entry.
- **[lean419/](lean419/)**: a shorter Lean 4.19 proof of the covering implication, assuming the three sieve estimates.

Rahil Banthia directed the investigation. OpenAI Codex assisted with the derivation, writing and formalization. Anthropic's Claude (via Claude Code) and Google's Gemini 4 Neon (via Antigravity) assisted with the December 4 revision.
