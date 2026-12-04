# Lean verification of the two logarithmic gains

The declarations below have no analytic hypotheses. Both are asymptotic at the natural-number filter `atTop`.

| Module and declaration | Statement |
| --- | --- |
| [ExplicitUnrestricted](ExplicitUnrestricted.lean), `LogGain.Verified.one_thirty_second` | For one independently chosen residue per prime through $x$, the greatest length of a covered interval satisfies $Y(x)=O(x^2/(\log x)^{2+1/32})$. |
| [GeneralKExact](GeneralKExact.lean), `LogGain.GeneralK.signed_jacobsthal_log_1_32` | For arbitrary positive moduli with at most $k$ prime factors counted without multiplicity, allowing every signed interval start, $h(k)=O(k^2/(\log k)^{1/32})$. |

[Comparison.lean](Comparison.lean) also proves that each function is little-o of its respective earlier upper bound, $x^2/((\log x)^2(\log\log x)^2)$ for $Y$ and $k^2/(\log\log k)^2$ for $h$. It verifies by definitional equality the covering predicate and natural supremum in the Erdős #687 statement. [Formal Conjectures definition of $Y$](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/687.lean#L65) · [Definition of a covering](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/GreensOpenProblems/46.lean#L48)

[HighRetentionCore.lean](HighRetentionCore.lean) keeps an explicit share of the published reference count. [SharpProgression.lean](SharpProgression.lean) bounds each new class using a Selberg sieve estimate with an adjustable level from the PrimeNumberTheoremAnd development. [FixedTransfer.lean](FixedTransfer.lean) charges each prime using its own modulus and the reciprocal-prime sum. The manuscript and formalization use different proved numerical margins and obtain the same exponent. The upstream Apache 2.0 [license text](LICENSE-upstream.txt) is included for the adapted error-assembly proofs in [RetentionBudget.lean](RetentionBudget.lean). [OpenAI’s source](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/NumberTheory/Jacobsthal) · [Mellendijk's Selberg bound](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/BrunTitchmarsh.lean)

The two signed-interval definitions in [SignedIntervals.lean](SignedIntervals.lean) are from the Formal Conjectures statement of Erdős #970. Copyright 2026 The Formal Conjectures Authors. [Original definitions](https://github.com/google-deepmind/formal-conjectures/blob/8f228f29e9b56002251133eb417e1e2019265d63/FormalConjectures/ErdosProblems/970.lean) · [Apache 2.0 license](LICENSE-upstream.txt)

## Reproduce

Use Lean 4.34.1 and the OpenAI math checkout at commit `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`. From its `lean/` directory, prepare the dependencies and build the target libraries. The upstream project uses a pinned manifest and applies compatibility patches in its Lake update hook. These are the upstream Lake commands. Our local build used the same source pins and compatibility patches, the matching mathlib cache, and the targeted import closure.

    lake update
    lake exe cache get
    lake build +OAI.NumberTheory.Jacobsthal.Conclusions.SourceRootCompletion:olean +OAI.NumberTheory.Jacobsthal.Estimates.RootCutoffSurvivors:olean @PrimeNumberTheoremAnd/+PrimeNumberTheoremAnd.BrunTitchmarsh:olean
    lake env python /absolute/path/to/lean434/replay.py

The [replayer](replay.py) verifies the pinned source checkout and mathlib revision, recompiles the local sources in a fresh temporary directory, imports the target theorems in a new process and rechecks the three final modules with Lean's `leanchecker`. The expected transitive axioms are propositional extensionality, classical choice and quotient soundness. `--jobs 2` allows two local builds at once if memory permits. The [replay](replay.json) records module hashes, exact statements, axiom reports and checker output. See the [upstream build receipt](upstream-replay.json) for the dependency build and [upstream instructions](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/README.md) for OpenAI's package setup.
