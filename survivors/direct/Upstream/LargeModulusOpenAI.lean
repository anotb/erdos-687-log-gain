/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0

The scale estimate and the rectangle error below are adapted from
OpenAI, OAI/NumberTheory/Jacobsthal/Estimates/SourceLargePairBound.lean
(revision fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb).
-/
module

public import PrimeCover.LargeModulusScale
public import OAI.NumberTheory.Jacobsthal.Estimates.SourceLargePairBound

@[expose] public section

/-! # The OpenAI pair sieve with sampled moduli

The original source theorem uses a product of primes up to w as the upper
bound for T₀. Here T₀ also includes sampled and pinned primes above w. We
use the finite sieve directly, and verify its scale estimates with Z² in
place of the smaller product. This change increases the exponent in the
bound on H T₀ from 12 to 13.
-/
noncomputable section
open Filter OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosHyperbolaError ErdosHyperbolaWeighted ErdosVarianceLargeCount
  ErdosInverseBoxHeight ErdosInverseEuler ErdosVarianceSmallModel
  ErdosVarianceLargeScale ErdosPrimeInputs.PrimeProductOmissions
namespace PrimeCover.LargeModulus

private theorem sampled_hyperbola_scales (alpha : ℝ) (halpha : 0 < alpha) :
    ∀ᶠ z : ℝ in atTop,1 < z ∧ ∀ (R : ℝ),z^alpha ≤ R →
      ∀ (H T0 : ℕ),1 ≤ H → 1 ≤ T0 →
        (H : ℝ) ≤ R*(sourceZ z)^11 → (T0 : ℝ) ≤ (sourceZ z)^2 →
        1 < R ∧ ((H*T0 : ℕ) : ℝ) ≤ R^((101 : ℝ)/100) ∧
          slowHyperbolaFactor (H*T0) T0 ≤ R^((1 : ℝ)/100) := by
  obtain ⟨A,hA,hdiv⟩ := divisor_log_square_subpower 3 (by norm_num : (0 : ℝ) < 1/1000)
  let C := completionConstant*A
  have hconst := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/1000)).comp
    (tendsto_rpow_atTop halpha)).eventually_ge_atTop C
  filter_upwards [source_Z_power_R alpha (1/100) 13 halpha (by norm_num) (by decide),
    source_Z_power_R alpha (1/100) 2 halpha (by norm_num) (by decide), hconst]
    with z hZ13 hZ2 hconstz
  refine ⟨hZ13.1,?_⟩
  intro R hRlo H T0 hH hT0 hHhi hT0M
  have hz0 : 0 < z := by linarith [hZ13.1]
  have hR1 : 1 < R := (Real.one_lt_rpow hZ13.1 halpha).trans_le hRlo
  have hR : 0 < R := by linarith
  have hZ : 0 < sourceZ z := Real.exp_pos _
  have hT0R : (T0 : ℝ) ≤ R^((1 : ℝ)/100) := hT0M.trans (hZ2.2 R hRlo)
  have hN : ((H*T0 : ℕ) : ℝ) ≤ R^((101 : ℝ)/100) := by
    calc
      _ = (H : ℝ)*(T0 : ℝ) := Nat.cast_mul _ _
      _ ≤ (R*(sourceZ z)^11)*(sourceZ z)^2 := mul_le_mul hHhi hT0M (Nat.cast_nonneg _) (by positivity)
      _ = R*(sourceZ z)^13 := by ring
      _ ≤ R*R^((1 : ℝ)/100) := mul_le_mul_of_nonneg_left (hZ13.2 R hRlo) hR.le
      _ = R^(1 : ℝ)*R^((1 : ℝ)/100) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hR];norm_num
  have hN1 : 1 ≤ H*T0 := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
  have hN2 : ((H*T0 : ℕ) : ℝ) ≤ R^(2 : ℝ) :=
    hN.trans (Real.rpow_le_rpow_of_exponent_le hR1.le (by norm_num))
  have hNp : (((H*T0 : ℕ) : ℝ)^((1 : ℝ)/1000)) ≤ R^((1 : ℝ)/500) := by
    calc
      _ ≤ (R^(2 : ℝ))^((1 : ℝ)/1000) := Real.rpow_le_rpow (Nat.cast_nonneg _) hN2 (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hR.le];norm_num
  have hsqrt : Real.sqrt T0 ≤ R^((1 : ℝ)/200) := by
    calc
      _ ≤ Real.sqrt (R^((1 : ℝ)/100)) := Real.sqrt_le_sqrt hT0R
      _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_mul hR.le];norm_num
  have hC : C ≤ R^((3 : ℝ)/1000) :=
    hconstz.trans (Real.rpow_le_rpow (Real.rpow_nonneg hz0.le alpha) hRlo (by norm_num))
  have hfactor : slowHyperbolaFactor (H*T0) T0 ≤ R^((1 : ℝ)/100) := by
    calc
      _ = completionConstant*((H*T0).divisors.card : ℝ)^3*
          (Real.log (2*((H*T0 : ℕ) : ℝ)))^2*Real.sqrt T0 := rfl
      _ ≤ completionConstant*(A*(((H*T0 : ℕ) : ℝ)^((1 : ℝ)/1000)))*Real.sqrt T0 := by
        exact mul_le_mul_of_nonneg_right (by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hdiv (H*T0) hN1) completionConstant_pos.le)
          (Real.sqrt_nonneg _)
      _ = C*(((H*T0 : ℕ) : ℝ)^((1 : ℝ)/1000))*Real.sqrt T0 := by dsimp [C];ring
      _ ≤ R^((3 : ℝ)/1000)*R^((1 : ℝ)/500)*R^((1 : ℝ)/200) := by
        exact mul_le_mul (mul_le_mul hC hNp (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
          hsqrt (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hR,← Real.rpow_add hR];norm_num
  exact ⟨hR1,hN,hfactor⟩

private theorem cell_le (H a b : ℕ) (C k u v m : ℤ) (L : Finset ℕ)
    (x x' y y' : ℝ) :
    cell H a b C k u v m L x x' y y' ⊆
      siftedSourcePairs H a b C k u v m x x' y y' true true true true L := by
  classical
  intro t ht
  simp only [cell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Int.ceil_le,
    Int.le_floor] at ht
  obtain ⟨⟨hx, hy⟩,hu,hv,hm,hc,hl⟩ := ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨?_,?_⟩,by simp,hu,hv,hm,hc⟩,hl⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Int.ceil_le.mpr hx.1, Int.le_floor.mpr hx.2⟩,hx⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Int.ceil_le.mpr hy.1, Int.le_floor.mpr hy.2⟩,hy⟩

theorem eventual_sieved (α : ℝ) (hα : 0 < α) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ z : ℝ in atTop, ∀ d : Bin, z ^ α ≤ d.R →
      2 ≤ d.H → Int.gcd d.C d.H = 1 → d.R ^ (4/5 : ℝ) ≤ d.H →
      (d.H : ℝ) ≤ d.R * scale z ^ 11 → d.Sieved A (scale z ^ 2) := by
  obtain ⟨A,hA,hh⟩ := finite_large_pair_bound
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (hh.and eventual_large_error_budgets)
  refine ⟨A,hA,?_⟩
  filter_upwards [sampled_hyperbola_scales α hα,
    (tendsto_rpow_atTop hα).eventually_ge_atTop R₀] with z hscale hR
  intro d hlo hH hg hmin hmax a b ha hb hsf hsup hcop hc
  let L := reducedPrimes ⌊largeSieveCutoff d.R⌋₊ (d.H * b)
  obtain ⟨hfinite,he⟩ := hR₀ d.R (hR.trans hlo)
  have hH₁ : 1 ≤ d.H := by omega
  obtain ⟨_, hN, hF⟩ := hscale.2 d.R hlo d.H a hH₁ ha hmax hc
  refine ⟨L, ?_, ?_⟩
  · intro l hl
    obtain ⟨hlp, hle⟩ := LargePrimeDeletion.mem_cutoffPrimes.mp (Finset.mem_sdiff.mp hl).1
    have hr := zero_lt_one.trans d.hR
    have hp : 0 ≤ largeSieveCutoff d.R := Real.rpow_nonneg hr.le _
    exact ⟨hlp, ((Nat.le_floor_iff hp).mp hle).trans (largeSieveCutoff_lt d.R d.hR).le⟩
  intro k u v m hu hv x x' y y' hx hW hy hY
  have hm := hfinite.2 d.H a b hH ha hb hsf hsup hcop d.C k u v m hg hu hv
    x x' y y' hx hy hY true true true true
  have hHN : (d.H : ℝ) ≤ ((d.H * a : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.le_mul_of_pos_right d.H ha)
  have hN₀ : (0 : ℝ) < ((d.H * a : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hH₁ ha)
  have hF₀ : 0 ≤ slowHyperbolaFactor (d.H * a) a := by
    have hf := completionConstant_pos.le
    unfold slowHyperbolaFactor
    positivity
  have hb' := large_error_algebra d.R _ _ (x' - x) (y' - y) d.hR hN₀ hF₀ hF
    (hmin.trans hHN) hN (sub_nonneg.mpr hx) hW (sub_nonneg.mpr hy)
    (hY.trans (mul_le_mul_of_nonneg_left hHN (by norm_num))) he.2.1 he.2.2
  rw [hyperbolaEnvelope_factor] at hm
  exact (Nat.cast_le.mpr (Finset.card_le_card (cell_le d.H a b d.C k u v m L x x' y y'))).trans
    (hm.trans (add_le_add le_rfl hb'))

end PrimeCover.LargeModulus
