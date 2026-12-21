# Dependency sources

The 762 Lean modules here are the dependency part of the import closure of
`Solution`. They consist of 731 OAI, 19 PrimeNumberTheoremAnd, 7 StrongPNT
and 5 AbsorptionCutoff modules. Each has the same bytes as its counterpart
in [Rahil Banthia's 841-module port](https://github.com/anotb/erdos-687-palomar/tree/448df91424da4b0908348bfaa4b92a6275d7cfb0/deps).
We omitted 79 unused modules and retained the license and attribution files.

[provenance.json](provenance.json) lists direct imports under `targets`.
A module name corresponds to its dotted components joined by slashes
followed by `.lean`. For each file, `original_sha256_lf` identifies the
source after the listed upstream patches and LF normalization. This digest
also occurs in the original companion's `verification/upstream-lock.json`.
The digest `module_sha256` identifies the bytes shipped here.
The seven StrongPNT files were additions in the
[OpenAI patch](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/patches/StrongPNT-lean4341.patch).
See [NOTICE](NOTICE) for the license boundary.

## Changes made in Banthia's port

The original port added `module`, public imports and an exposed public
section. Its full compatibility work for Lean v4.35.0-rc2 and Mathlib
065356127 included the following changes. Some affected files may lie
outside this subset.

- Removed `private` from helper declarations used by exposed definitions or later
  proofs (ConeMap, PairCollisionCount, FiniteHistorySupport).
- Marked two tactic-implementation functions `meta` (AdditiveCombination).
- Renamed lemmas that Mathlib renamed (`MonoidHom.coe_coe` to `MonoidHom.coe_ofClass`,
  `SetLike.not_le_iff_exists` to `IsConcreteLE.not_le_iff_exists`).
- Parenthesised the element of four singleton sets that the new parser misreads.
- Replaced proof steps that no longer elaborate (`rfl`, `rw`, `apply`, `convert`) with
  equivalent ones.
- Raised one theorem's heartbeat limit (EulerProductRatio).
