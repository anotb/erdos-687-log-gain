# A logarithmic gain for unrestricted prime coverings

**Rahil Banthia · Working paper v0.1.0 · December 3, 2026**

Let $Y(x)$ be the greatest number of consecutive positions that can be covered by choosing one residue class for each prime up to $x$. As $x$ tends to infinity, the [research note](note.pdf) derives

$$Y(x)\ll \frac{x^2}{(\log x)^{2+1/32}}.$$

Every residue assignment is allowed. The same argument gives $h(k)\ll k^2/(\log k)^{1/32}$ for the largest Jacobsthal function of a number with at most $k$ distinct prime factors. The estimates are asymptotic. Erdős's question about the full order of growth remains open. [Formal statement of Erdős 687](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/687.lean)

## Where the gain comes from

OpenAI's Theorem 1.2 lower-bounds how many positions remain after all primes through $z$. Banks, Ford and Tao give an upper bound on the number one further prime class can remove. We sum that cost separately for the primes from $z$ to $z(\log z)^{1/64}$. At that cutoff, the guaranteed count still exceeds the total cost. The note tracks the constant in the survivor estimate using the published reference-tree integrals. The [arithmetic appendix](constants.md) and its [exact checker](verify_constants.py) give the numerical inequalities.

The comparison is with the $x^2/((\log x)^2(\log\log x)^2)$ upper bound stated by HJ van Veen. A fixed positive power of $\log x$ eventually exceeds $(\log\log x)^2$. We have not established priority beyond the sources checked or obtained external peer review. [OpenAI's quantitative theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/introduction.tex#L130-L157) · [Banks, Ford and Tao, §2.3](https://doi.org/10.1007/s00222-023-01199-0) · [Van Veen's bound and Lean proof](https://github.com/30k30/scholia/tree/b072c89c3edac06521868e32cc15b2bc91bd8533/erdos-687)

## Verification

Run the exact arithmetic checker with Python 3.

    python verify_constants.py

The [Lean 4.19 sources](lean419/) check the implication from uniform sieve estimates to the bound on the supremum. The exact coefficient version takes three explicit quantitative inputs: the initial survivor count, a per-prime progression bound and the prime reciprocal sum with its leading coefficient. The version asserting some positive logarithmic gain proves a sufficient reciprocal sum itself. The paper supplies the analytic inputs. The general-$k$ corollary is proved in the note.

From a built mathlib checkout at revision c44e0c8ee63ca166450922a373c7409c5d26b00b, use Lean 4.19.0 and run

    lake env python /path/to/lean419/replay.py

The replay compiles the local sources into a fresh directory and prints source hashes and axiom reports. This is a local kernel check of the stated implications. See [the arithmetic](constants.md) for the explicit coefficients used on paper.

## Attribution

Rahil Banthia directed the investigation. OpenAI Codex assisted with the derivation, drafting, and Lean formalization. The quantitative survivor theorem belongs to OpenAI. The progression subtraction method appears in Banks, Ford and Tao. Van Veen's derivation of the earlier unrestricted bound is the comparison. Cite the note using [CITATION.cff](CITATION.cff).
