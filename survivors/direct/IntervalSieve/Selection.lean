/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0

Adapted from Upstream/InverseLists.lean, Upstream/PrunedLists.lean and
Upstream/Main.lean. The same local inverse and sieve estimates feed the
first-bin version of the cut selection.
-/
module

public import IntervalSieve.SelectionLists
public import IntervalSieve.Grouped
public import Upstream.InverseLists
public import Upstream.SmallArithmetic

@[expose] public section

namespace PrimeCover.IntervalSieve
open SieveTree.Interior SieveTree.Frozen.Source

/-- The three error budgets can be made arbitrarily small, while retaining
the gain from every selected first-prime bin. The threshold is uniform in
the prescribed residue classes. -/
theorem estimates (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) : PrunedEstimates k c := by
  have hlists : BoundedLists :=
    polynomial_to_bounded (polynomial_of_inverse inverse_lists small_arithmetic)
  have hm := mass_of_lists (k := k) (profitable_pruned k hk) hlists
  exact estimates_of_boundary input_sieve input_tail (boundary_of_mass hm) hc

end PrimeCover.IntervalSieve
