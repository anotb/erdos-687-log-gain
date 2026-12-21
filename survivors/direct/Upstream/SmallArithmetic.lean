/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.PolynomialReduction
public import Upstream.SmallBrun
public import Upstream.SmallModulusRemainder
public import PrimeCover.SmallModulusInput

@[expose] public section

/-! # Arithmetic input for the small-modulus transfer

First choose the domination constant from the prime-fibre bound.
The sieve then supplies a height exponent uniform in the bin width.
A valid sample, together with any of its allowed pins and all the
small primes, respects the enlarged progression-modulus bound Z².
-/
noncomputable section
open Filter Finset
namespace PrimeCover.SieveTree.Frozen.Source
open LargeModulus Sampling Sampling.SmallModulus Sampling.NullModel

theorem small_arithmetic : SmallArithmetic := by
  intro K ε α _ hα
  obtain ⟨A,hA,hbr⟩ := brun hα
  refine ⟨A,hA,?_⟩
  intro ζ hζ hζ'
  obtain ⟨C,hC,hsift⟩ := sift_regime_openAI K (transferPower K) hζ
  refine ⟨1,zero_lt_one,?_⟩
  intro ξ hξ hξ'
  refine ⟨C,hC.le,?_⟩
  filter_upwards [hbr ξ hξ hξ', hsift ξ hξ, observed_scale K,
    tendsto_w_atTop.eventually_ge_atTop 1] with z hz hs hcap hw
  intro d hR hd x N m S hel hC' hr hm hS hh hbig hcop hH
  obtain ⟨l,r,hl,hy,hx,hmem,hf⟩ := hz d hd hR hC' hh hH hcop
  have hyc := (mul_le_mul_of_nonneg_left hbig.le hξ.le).trans hx
  refine input_of_fibres hw hζ' hH hl hy hyc hs hf hmem hel hr hm hS ?_
  intro I hi hsize
  obtain ⟨T,ht,hsub⟩ := mem_pins.mp hS
  exact hcap (fun i h => (hr.band i h).2) (hsub.trans (hr.subset T ht))
    ((card_le_card hsub).trans ((hr.card T ht).trans_le hm)) hi hsize

end PrimeCover.SieveTree.Frozen.Source
