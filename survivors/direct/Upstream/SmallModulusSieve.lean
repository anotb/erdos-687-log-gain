/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0

The sieve argument below adapts coprimePositionSurvivors_estimate,
OpenAI, OAI/NumberTheory/Jacobsthal/Sieve/CoprimePositionSieve.lean,
revision fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. The support and
forbidden sets here are arbitrary and may be acted on by affine maps.
-/
module

public import PrimeCover.SmallModulusSieve
public import OAI.NumberTheory.Jacobsthal.Sieve.EulerProductRatio

@[expose] public section

/-! # The dimension-two coprime-interval estimate from OpenAI -/

open Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosVarianceMoments
noncomputable section
namespace PrimeCover.Sampling.SmallModulus
open scoped Classical

private theorem sifted_eq (H : ℕ) (b c : ℝ) (P : Finset ℕ) (J : Exclusions) :
    ((sifted H b c P J).card:ℝ) =
    ∑ k ∈ unitIntervalIntegers H b c, (1:ℝ) * BonferroniBlocks.survives P
      (fun p => (k:ZMod p) ∈ J p) := by
  have he : intervalUnits H b c = unitIntervalIntegers H b c := by
    ext t
    rw [intervalUnits,unitIntervalIntegers,mem_filter]
  rw [sifted,he,natCast_card_filter]
  refine sum_congr rfl fun k _ => ?_
  simp only [one_mul, BonferroniBlocks.survives]
  split_ifs <;> rfl

theorem sieve_estimate_openAI : SieveEstimate := by
  intro W s hw hs H hh P hp b c hbc J hj hfull
  have hprime := fun p h => (hp p h).1
  have hsize := fun p h => (hp p h).2.1
  have hcop := fun p h => (hp p h).2.2
  have hg (p) (_ : p ∈ P) : 0 ≤ residueDensity J p := by
    unfold residueDensity
    positivity
  have hd (p) (h : p ∈ P) : residueDensity J p ≤ 2/(p:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hj p h) (Nat.cast_nonneg p)
  have h₂ (h : 2 ∈ P) : residueDensity J 2 ≤ 1/2 := by
    have hle : (J 2).card ≤ 1 := Nat.lt_succ_iff.mp (hfull 2 h)
    unfold residueDensity
    norm_num
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num)
  have hX : 0 ≤ (c-b) * (H.totient/(H:ℝ)) := mul_nonneg (sub_nonneg.mpr hbc) (by positivity)
  have hf := RealFundamentalSieve.fundamental_lemma (unitIntervalIntegers H b c)
    (fun _ => 1) (fun _ _ => zero_le_one)
    (fun p t => (t : ZMod p) ∈ J p) W s P _ (residueDensity J)
    hw hs hX hprime hsize hg hd h₂
  have hD : 1 ≤ W^s := Real.one_le_rpow (by linarith) (by linarith)
  have hr := remainder_sum_bound H hh P hprime hcop J b c hbc W s hD
  rw [sifted_eq]
  exact hf.trans (add_le_add le_rfl hr)

end PrimeCover.Sampling.SmallModulus
