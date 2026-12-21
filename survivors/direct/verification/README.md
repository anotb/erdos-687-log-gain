# Local verification

The pinned Lean project built with `lake build Solution`. The [audit](audit.txt)
prints the declarations and the axioms on which the proofs depend. The three
standard Lean axioms are propositional extensionality, choice and quotient
soundness. The library sources contain no proof placeholders, custom axiom
declarations or native decision proofs.

We compared the selected theorems with a separate Mathlib-only statement file.
The comparison target and proof were exported with Lean 4.35.0-rc2 on Windows.
Lean Comparator ran against those exports under Linux. Its [log](comparator.txt)
records the con-ron, NanoDa and Lean kernel checks. The comparison specification
and large exports are separate from this archive. No proof imports the
specification. The hashes below identify the local comparison files. This is a
local check and carries no endorsement or registry status.

## Compared declarations

- `BanksFordTao.W_attained`
- `BanksFordTao.W_le`
- `BanksFordTao.tendsto_W`
- `PrimeCover.IntervalSieve.many_survivors`

## SHA-256

    6dd955fd26a802ff6e9a3b2cd37a8ccf4842e1efcda263f2d7964ff67db981cb  Challenge.ndjson
    087d0870cff621f811a34d1bd0ab95b5c83c5ce23e0843af735c75ae8baf6bfb  Solution.ndjson
    50d79d5578f72b9b5852d796ea8049f9387332000c1cada8d2cda2a74871001d  Challenge.lean
    fb51a73a058c5d67788378eeb0547b29a57e1a74f4f0609365dc6ade3ccc3731  comparator.json
