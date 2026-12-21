/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulus
public import Upstream.LargeModulusOpenAI
public import Upstream.InteriorOpenAI

@[expose] public section

/-! # Large-modulus transfer with both sieve inputs supplied -/
namespace PrimeCover.LargeModulus

/-- For a single rational in the large-modulus range, the fraction of
aligned primes producing a frozen mark at any pin is at most w⁻ᴹ. -/
theorem transfer (K M : ℕ) {α ξ ε : ℝ} (hα : 0 < α)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hε : 0 < ε) :
    Transfer K M α ξ ε :=
  transfer_of_pair_sieve SieveTree.Interior.input_sieve K M hα hξ hξ' hε
    (eventual_sieved α hα)

end PrimeCover.LargeModulus
