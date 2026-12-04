# A logarithmic gain for unrestricted prime coverings

Rahil Banthia · December 3, 2026

Choose one residue class modulo each prime up to $x$. How long an interval can their union cover? Writing $Y(x)$ for the greatest possible length, we prove

$$Y(x)\ll \frac{x^2}{(\log x)^{2+1/32}}.$$

The previous bound derived by H. J. van Veen has denominator $(\log x)^2(\log\log x)^2$. The gain replaces the iterated-logarithm factor with a fixed power of $\log x$. The order of growth asked for in Erdős problem 687 remains open. [Paper (PDF)](note.pdf) · [Van Veen’s derivation](https://github.com/30k30/scholia/tree/b072c89c3edac06521868e32cc15b2bc91bd8533/erdos-687) · [Problem statement](https://github.com/google-deepmind/formal-conjectures/blob/8f228f29e9b56002251133eb417e1e2019265d63/FormalConjectures/ErdosProblems/687.lean)

The same argument bounds the length needed to guarantee an integer coprime to any modulus with at most $k$ distinct prime factors. For the maximal Jacobsthal function, it gives

$$h(k)\ll\frac{k^2}{(\log k)^{1/32}}.$$

## Proof

OpenAI’s survivor theorem counts the integers left uncovered after sieving an interval of length $\lfloor z^2/(\log z)^2\rfloor$ by all primes up to $z$. We use the progression estimate of Banks, Ford and Tao to bound how many of those integers each further prime can cover. Summing over $z<p\le z(\log z)^{1/64}$ costs less than the initial count, for every choice of residue classes. At least one integer survives at the larger cutoff. [OpenAI, Theorem 1.2](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf) · [Banks, Ford and Tao, §2.3](https://doi.org/10.1007/s00222-023-01199-0)

## Sources and verification

The [manuscript](note.pdf) gives both proofs and relates the covering problem to gaps between integers coprime to a primorial. [LaTeX source](note.tex)

The [arithmetic appendix](constants.md) gives the numerical bounds used in the paper. To reproduce the rational calculations, run `python verify_constants.py`.

Lean 4.34.1 proves both bounds from the pinned Jacobsthal and sieve libraries. The formal proof uses a survivor coefficient of $0.0339$ and a progression coefficient of $2.14$. [Covering theorem](lean434/ExplicitUnrestricted.lean) · [Jacobsthal theorem](lean434/GeneralKExact.lean) · [Reproduce the proof](lean434/README.md)

The [Lean 4.19 sources](lean419/) give a shorter proof of the covering implication assuming the three sieve estimates. Its replay uses mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

Rahil Banthia directed the investigation. OpenAI Codex assisted with the derivation, writing and formalization. [Citation](CITATION.cff)
