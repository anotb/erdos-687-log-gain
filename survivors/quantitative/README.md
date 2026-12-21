# A quantitative lower bound for the interval sieve of Banks, Ford and Tao

Rahil Banthia · 21 December 2026

[Four-page note](paper/rate.pdf) · [LaTeX](paper/rate.tex) · [Lean statements and proofs](Solution.lean) · [Axiom audit](Audit.lean)

Choose one forbidden residue class for every prime. Let $W_y$ be the smallest number of integers in $[0,y]$ that avoid all the chosen classes at primes $p\le\sqrt{y/\log y}$. We prove

$$W_y \gg y\frac{(\log\log y)^2}{(\log y)^2}.$$

This gains a factor of order $\log\log y$ over the lower estimate in [Banks, Ford and Tao, (1.12)](https://arxiv.org/pdf/1908.08613#page=5). They ask about improving these bounds in [§1.7, question 1](https://arxiv.org/pdf/1908.08613#page=8). The order of $W_y$ and the near-linear bound in [Erdős 687(iii)](https://github.com/google-deepmind/formal-conjectures/blob/1395422585c3a28bde1474d7229bac59fa253b0c/FormalConjectures/ErdosProblems/687.lean) remain open in this work.

## What Lean checks

| Declaration | Statement |
| --- | --- |
| [W_lower and tendsto_W](Solution.lean) | The displayed bound and divergence of the ratio to the earlier lower scale, for a real endpoint including zero. |
| [survivor_count](Solution.lean) | For some $\delta>0$, at least $\delta m(\log\log m)^2/(\log m)^2$ integers in $[0,m)$ survive the primes strictly below $\sqrt m\exp(\delta(\log\log m)^2)$. |
| [arbitrary_primes](Solution.lean) | For some $c>0$, every sufficiently large $k$, and every integer $m\ge k^2\exp(-c(\log\log k)^2)$, at least $cm(\log\log m)^2/(\log m)^2$ survive any set of at most $k$ primes, with no size restriction. |

The [minimum](IntervalRate/Minimum.lean) is over every assignment. Lean proves that the minimum is attained. In the other two estimates the thresholds are uniform over the assignments as well.

## How the proof works

The [December 15 Jacobsthal proof by xiao-qiu-qiu](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/releases/tag/v2.0.0) already gives the scale of the length threshold in the last row. Its intermediate estimates provide a rational approximation to most choices in a sparse sieve and a test using Dirichlet characters. We [count uncovered points in the test](IntervalRate/Partial.lean) and [apply the test](IntervalRate/Initial.lean). Too few survivors would [force a real zero](IntervalRate/Selection.lean) excluded by [OpenAI’s Dirichlet nonvanishing theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean).

The remaining steps [increase the cutoff](IntervalRate/Beyond.lean) and [allow an arbitrary set of primes](IntervalRate/Arbitrary.lean). These are deductions from earlier results. No claim of priority is made. A [second proof](../direct/README.md) obtains the divergence without the additional nonvanishing theorem.

## Reproduction

Run these commands in this directory with elan and the pinned Lean 4.34.1 toolchain. The first build includes several thousand modules.

~~~sh
lake exe cache get
lake build Solution
lake env lean Audit.lean
~~~

[Verification details](verification/README.md) describe the Windows and Linux checks. Each of the six audited results uses only propositional extensionality, classical choice and quotient soundness.

Rahil Banthia directed this work. OpenAI GPT 6.3 Astra developed the deduction and wrote the Lean proof and paper. Gemini 4 Neon reviewed the manuscript. See the [notices](NOTICE), [Jacobsthal source history](h2/PROVENANCE.md) and [Dirichlet sources](dirichlet/attribution/README.md) for third-party contributions and terms. The [license](LICENSE) applies to this project’s own material.
