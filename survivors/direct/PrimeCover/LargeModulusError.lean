/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusScale

@[expose] public section

/-! # Uniform control of the additive counting error

All bin populations are normalized by the full bin size. The width ξ is
fixed before the large parameter tends to infinity.
-/
noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus
open Sampling NullModel SieveTree

theorem pieces_exist {C : ℤ} {H : ℕ} {R Z : ℝ} (hR : 0 < R) (hZ : 1 ≤ Z)
    (hC : |(C : ℝ)| ≤ R * H * Z ^ 12) :
    ∃ K : ℕ, 0 < K ∧ 2 * |(C : ℝ)| ≤ H * R * K ∧ (K : ℝ) ≤ 4 * Z ^ 12 := by
  let x := 2 * Z ^ 12
  have hx : 2 ≤ x := by linarith [one_le_pow₀ (n := 12) hZ]
  have hx₀ : 0 ≤ x := by linarith
  refine ⟨⌈x⌉₊, Nat.ceil_pos.mpr (by linarith), ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (Nat.le_ceil x) (show 0 ≤ (H : ℝ) * R by positivity)
    unfold x at *
    linarith
  · have h := Nat.ceil_lt_add_one hx₀
    unfold x at *
    linarith

theorem log_power (M : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ y : ℝ in atTop, (Real.log y) ^ M ≤ y ^ β := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (isLittleO_log_rpow_rpow_atTop (M : ℝ) hβ).bound zero_lt_one] with y hy hh
  simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg
    (pow_nonneg (Real.log_nonneg hy.le) M), one_mul, abs_of_nonneg
    (Real.rpow_nonneg (zero_le_one.trans hy.le) _)] using hh

theorem scale_power (M : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ z : ℝ in atTop, scale z ^ M ≤ z ^ β := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop ((M : ℝ) / β))] with z hz hl h
  change 1 ≤ Real.log (Real.log z) at hl
  change (M : ℝ) / β ≤ Real.log (Real.log z) at h
  rw [scale, ← Real.exp_nat_mul, Real.rpow_def_of_pos (zero_lt_one.trans hz),
    Real.exp_le_exp]
  rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hl)]
  nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hβ).mp h) (Real.log_pos hz).le]

theorem Bin.eventual_error (M : ℕ) {α ξ : ℝ} (hα : 0 < α) (hξ : 0 < ξ) :
    ∀ᶠ z : ℝ in atTop, ∀ d : Bin, z ^ α ≤ d.R → ξ ≤ d.ξ →
      (d.K : ℝ) ≤ 4 * scale z ^ 12 → d.error (scale z ^ 2) ≤ 1 / w z ^ M := by
  have hb : (0 : ℝ) < 1/40 := by norm_num
  have he := mul_pos hα hb
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp ((log_power 1 hb).and
    ((tendsto_rpow_atTop hb).eventually_ge_atTop (64 / ξ)))
  filter_upwards [eventually_LargeAt 0, scale_power 16 he, log_power M he,
    (tendsto_rpow_atTop hα).eventually_ge_atTop R₀,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1)]
    with z hz hZ hlog hR hll
  intro d hlo hwidth hK
  have hR' := zero_lt_one.trans d.hR
  have hz' := zero_lt_one.trans hz.one_lt
  have hw := zero_lt_one.trans hz.one_lt_w
  have hwl : w z ≤ Real.log z := div_le_self (Real.log_pos hz.one_lt).le (one_le_pow₀ hll)
  have hp : z ^ (α * (1 / 40 : ℝ)) ≤ d.R ^ (1 / 40 : ℝ) := by
    rw [Real.rpow_mul hz'.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hz'.le _) hlo hb.le
  obtain ⟨hl, hc⟩ := hR₀ d.R (hR.trans hlo)
  rw [pow_one] at hl
  have hwM := (pow_le_pow_left₀ hw.le hwl M).trans (hlog.trans hp)
  have hZ' : 0 < scale z := Real.exp_pos _
  have hn := (div_le_iff₀ (show 0 < 16 * Real.log d.R from mul_pos (by norm_num)
    (Real.log_pos d.hR))).mp d.hn
  rw [Bin.error, div_le_div_iff₀ d.n_pos (pow_pos hw _), one_mul]
  refine (le_of_mul_le_mul_right ?_ (show 0 < 16 * Real.log d.R from
    mul_pos (by norm_num) (Real.log_pos d.hR)))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hwidth hR'.le).trans hn)
  have h₁ := mul_le_mul (hZ.trans hp) hwM (by positivity) (by positivity)
  have h₂ := mul_le_mul h₁ hl (Real.log_pos d.hR).le (by positivity)
  have hl₀ := Real.log_pos d.hR
  have h₃ := mul_le_mul ((div_le_iff₀ hξ).mp hc) h₂ (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hR'.le (9/10 : ℝ))
  have hsum : d.R ^ (1/40 : ℝ) * ξ *
      (d.R ^ (1/40 : ℝ) * d.R ^ (1/40 : ℝ) * d.R ^ (1/40 : ℝ)) *
      d.R ^ (9/10 : ℝ) = ξ * d.R := by
    rw [mul_comm _ ξ, mul_assoc, mul_assoc]
    rw [← Real.rpow_add hR', ← Real.rpow_add hR', ← Real.rpow_add hR', ← Real.rpow_add hR']
    norm_num
  rw [hsum] at h₄
  refine le_trans ?_ h₄
  have hm := mul_le_mul_of_nonneg_right hK
    (show 0 ≤ 16 * scale z ^ 4 * d.R ^ (9/10 : ℝ) * w z ^ M * Real.log d.R by positivity)
  linarith only [hm]

end PrimeCover.LargeModulus
