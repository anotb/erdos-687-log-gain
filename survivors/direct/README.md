# Survivors in the interval sieve of Banks, Ford and Tao

Put the integers from zero to $y$ on a board. For every prime up to $\sqrt{y/\log y}$, choose a single remainder and cross out every number with that remainder. Let $W_y$ be the fewest integers that can remain. The choices can depend on one another and on the length of the interval.

The target is the improvement requested on the lower side of [Banks, Ford and Tao, Section 1.7, question 1](https://ford126.web.illinois.edu/wwwpapers/gaps-model.pdf#page=8). Their [equations (1.11) and (1.12)](https://ford126.web.illinois.edu/wwwpapers/gaps-model.pdf#page=5) define the minimum and give a lower estimate with leading coefficient 4. This proof gives

$$
\frac{W_y(\log y)^2}{y\log\log y}\longrightarrow+\infty .
$$

In other words, any fixed positive coefficient eventually works. The starting point can depend on the coefficient. No explicit rate of divergence is claimed here.

## Statements and proof

Read the [four-page proof](paper/survivors.pdf), [definitions](IntervalSieve/Extremal.lean) and [two final statements](IntervalSieve/Main.lean).

| Declaration | What it checks |
|---|---|
| `BanksFordTao.W_attained`, `BanksFordTao.W_le` | The infimum is achieved and bounds every assignment from below. |
| `BanksFordTao.tendsto_W` | The displayed limit for real $y$, with zero included and the inclusive prime threshold. |
| `PrimeCover.IntervalSieve.many_survivors` | For every fixed natural $b$ and real $C>0$, sufficiently large integers $y$ have at least $Cy\log\log y/(\log y)^2$ survivors in $[1,y]$ through the larger threshold $\sqrt y(\log y)^b$. The threshold in $y$ is uniform over all assignments. |

The argument starts with Hoonseok Yoon's two-length sieve. The three absolute errors in that proof remain within budget if some branches are removed. A fourth contribution is signed. We keep or remove each group as a whole according to the first prime bin, so its total stays nonnegative. Every removed upper branch returns at least its independent Euler product. Summing these contributions makes the coefficient as large as desired. The proof uses no separate seven-eighths nonvanishing theorem.

## Scope

The order of $W_y$ is still undetermined by this proof. It gives no fixed power improvement for the unrestricted maximum length in [Erdős #687](https://github.com/google-deepmind/formal-conjectures/blob/8f228f29e9b56002251133eb417e1e2019265d63/FormalConjectures/ErdosProblems/687.lean). There is no conclusion here about the asymptotic size of gaps between primes.

## Prior work

The proof uses [OpenAI's Jacobsthal library](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/NumberTheory/Jacobsthal), [Rahil Banthia's numerical margin and Lean port](https://github.com/anotb/erdos-687-palomar/tree/448df91424da4b0908348bfaa4b92a6275d7cfb0), and [Hoonseok Yoon's proof](https://github.com/hoonseokyoon/prime-coverings/tree/169633a04d66f84de6bec4fbcf1285be6b6850ad) accompanying his [paper](https://doi.org/10.5281/zenodo.25373124). See [NOTICE](NOTICE), [upstream source hashes](provenance/yoon-files.json) and [dependency details](deps/README.md). The new assembly, comparisons and proof files are under `IntervalSieve/`. Rahil Banthia directed the work. OpenAI GPT 6.3 Astra prepared the proof and paper. Gemini 4 Neon reviewed the paper.

No priority claim is made. A separate argument combining intermediate results of [the December 15 Jacobsthal proof](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/tree/48cf4ece9f334a68ddf817efcdada2e2bf14b989) and [OpenAI's earlier nonvanishing theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean) gives an additional factor of $\log\log y$ over the earlier lower scale. The [companion proof](../quantitative/README.md) formalizes that deduction separately.

## Reproduction

See the [local comparison record](verification/README.md) for the three kernel checks. Use Lean 4.35.0-rc2 with the pinned Mathlib commit. In a fresh checkout run

```sh
lake exe cache get
lake build Solution
lake env lean Audit.lean
```

Allow time for the vendored proof dependencies to build. [Audit.lean](Audit.lean) prints the exact minimum, statements and axioms. Only `propext`, `Classical.choice` and `Quot.sound` should occur in the axiom reports. The proof is self-contained apart from the toolchain and packages pinned in the Lake manifest.
