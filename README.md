# A logarithmic gain for unrestricted prime coverings

Rahil Banthia · December 4, 2026

Choose one residue class modulo each prime up to $x$. How long an interval can their union cover? Writing $Y(x)$ for the greatest possible length, we prove

$$Y(x)\ll \frac{x^2}{(\log x)^{2+1/8}}.$$

We also prove a bound for the maximal Jacobsthal function $h(k)$: for each positive modulus with at most $k$ distinct prime factors, every interval of length $h(k)$ contains an integer coprime to that modulus.

$$h(k)\ll\frac{k^2}{(\log k)^{1/8}}.$$

Previously, [OpenAI](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf) proved $h(k)\ll k^2/(\log\log 3k)^2$, from which [H. J. van Veen](https://github.com/30k30/scholia/tree/b072c89c3edac06521868e32cc15b2bc91bd8533/erdos-687) deduced $Y(x)\ll x^2/((\log x)^2(\log\log x)^2)$ via the Chinese remainder theorem (and formalized $Y(x)=o(x^2)$ in Lean). Our transfer replaces the iterated-logarithm factor in both bounds with a fixed power of $\log$. The order of growth asked for in [Erdős problem 687](https://github.com/google-deepmind/formal-conjectures/blob/8f228f29e9b56002251133eb417e1e2019265d63/FormalConjectures/ErdosProblems/687.lean) remains open.

## Proof

Our transfer argument extends a sieve cutoff from $z$ to $z(\log z)^{1/16}$ while controlling the loss from each additional residue class. The total loss is smaller than the initial survivor count, leaving an uncovered integer at the larger cutoff for every choice of classes.

An exact evaluation of the fourth loss term, a tighter cost-mass estimate, and a rebalanced error budget give the logarithmic saving of $1/8$. A second transfer carries the saving from primorials to arbitrary moduli with at most $k$ prime factors.

The proof starts from [OpenAI's quantitative survivor theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf) (Theorem 1.2). It uses the [progression estimate of Banks, Ford and Tao](https://doi.org/10.1007/s00222-023-01199-0) (§2.3) in the paper and [Arend Mellendijk's adjustable Selberg sieve](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/BrunTitchmarsh.lean) in Lean.

## Read and verify

- **[note.pdf](note.pdf)** ([LaTeX source](note.tex)): the research note proving both bounds and relating the covering problem to gaps between integers coprime to a primorial.
- **[constants.md](constants.md)** and `python verify_constants.py`: exact rational arithmetic checks and symbolic evaluation of the first four loss terms.
- **Lean 4.34.1 proofs** ([Covering theorem](lean434/ExplicitUnrestricted.lean) · [Jacobsthal theorem](lean434/GeneralKExact.lean) · [Reproduce](lean434/README.md)): complete proofs from the pinned libraries.
- **[Palomar package](https://github.com/anotb/erdos-687-palomar)** ([PALOMAR-2026-12-04-000091](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000091)): the Lean v4.35.0-rc2 port registered on Palomar, with a Mathlib-only challenge file checked by `lake comparator`.
- **Formal Conjectures** ([`erdos_687.variants.logarithmic_gain`](https://github.com/google-deepmind/formal-conjectures/blob/1395422585c3a28bde1474d7229bac59fa253b0c/FormalConjectures/ErdosProblems/687.lean#L204-L211) · [`erdos_970.variants.logarithmic_gain`](https://github.com/google-deepmind/formal-conjectures/blob/1395422585c3a28bde1474d7229bac59fa253b0c/FormalConjectures/ErdosProblems/970.lean#L77-L85)): both bounds recorded in Google DeepMind's repository, with the formal proof linked to the Palomar entry.
- **[lean419/](lean419/)**: a shorter Lean 4.19 proof of the covering implication, assuming the three sieve estimates.

Rahil Banthia directed the investigation. OpenAI Codex assisted with the derivation, writing and formalization. Anthropic's Claude (via Claude Code) and Google's Gemini 4 Neon (via Antigravity) assisted with this revision. [Citation](CITATION.cff)
