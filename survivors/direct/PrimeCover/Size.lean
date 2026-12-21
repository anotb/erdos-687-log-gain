/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Choosing the cutoff in the Jacobsthal bound

Set `z = k * (log k)^4`. The extra fourth power makes the elementary
upper bound on the remaining prime rows smaller than `c * N / (log z)^3`.
-/

noncomputable section
open Filter Asymptotics
namespace PrimeCover

/-- At a fixed logarithmic exponent, doubling the cutoff still fits before rounding. -/
private theorem cutoff_le_length (a : ℝ) :
    ∀ᶠ z : ℝ in atTop, z ≤ (lengthAt a z : ℝ) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop a (s := 1) zero_lt_one).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with z h hz1
  have hz : 0 < z := lt_trans zero_lt_one hz1
  have hd : 0 < (Real.log z) ^ a := Real.rpow_pos_of_pos (Real.log_pos hz1) a
  change ‖(Real.log z) ^ a‖ ≤ (1 / 2 : ℝ) * ‖z ^ (1 : ℝ)‖ at h
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hd, abs_of_pos hz] at h
  have h2 : 2 * z ≤ scale a z := by
    rw [scale, le_div_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_left h hz.le]
  unfold lengthAt
  linarith [Nat.lt_floor_add_one (scale a z)]

/-- The factor `(log x)^4` in the cutoff consumes eight logarithmic powers. -/
private theorem length_upper {b x : ℝ} (hb : 0 < b) (hx : 0 < x)
    (ht : 0 < Real.log x) (hxz : x ≤ x * (Real.log x) ^ 4) :
    (lengthAt (b + 8) (x * (Real.log x) ^ 4) : ℝ) ≤ scale b x := by
  have hl := Real.log_le_log hx hxz
  have hpos : 0 < Real.log (x * (Real.log x) ^ 4) := ht.trans_le hl
  unfold lengthAt scale
  refine le_trans (Nat.floor_le (by positivity)) ?_
  calc
    _ ≤ (x * (Real.log x) ^ 4) ^ 2 / (Real.log x) ^ (b + 8) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos ht _)
        (Real.rpow_le_rpow ht.le hl (by positivity))
    _ = _ := by
      rw [Real.rpow_add ht, show (8 : ℝ) = (↑(8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp

/-- The row count from primes above the cutoff is strictly below the survivor budget. -/
private theorem row_budget {x N c : ℝ} (hx : 0 < x) (hc : 0 < c)
    (ht : 1 ≤ Real.log x) (hlarge : 250 / c < Real.log x)
    (hN : x * (Real.log x) ^ 4 ≤ N) :
    x * (1 + N / (x * (Real.log x) ^ 4)) <
      c * N / (Real.log (x * (Real.log x) ^ 4)) ^ 3 := by
  let t := Real.log x
  let z := x * t ^ 4
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hz : 0 < z := by
    unfold z
    positivity
  have hN0 : 0 < N := hz.trans_le hN
  have hl : 0 < Real.log z :=
    ht0.trans_le (Real.log_le_log hx (le_mul_of_one_le_right hx.le (one_le_pow₀ ht)))
  have hl5 : Real.log z ≤ 5 * t := by
    rw [show z = x * t ^ 4 by rfl, Real.log_mul hx.ne' (by positivity), Real.log_pow]
    change t + (↑(4:ℕ) : ℝ) * Real.log t ≤ 5 * t
    norm_num
    linarith [Real.log_le_sub_one_of_pos ht0]
  have hz3 : 2 * (Real.log z) ^ 3 < c * t ^ 4 := by
    have hct : 250 < t * c := (div_lt_iff₀ hc).mp hlarge
    linarith [pow_le_pow_left₀ hl.le hl5 3, mul_lt_mul_of_pos_right hct (show 0 < t ^ 3 by positivity)]
  have hfrac : 2 / t ^ 4 < c / (Real.log z) ^ 3 :=
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr hz3
  have hratio : 1 ≤ N / z := (one_le_div hz).mpr hN
  calc
    x * (1 + N / z) ≤ x * (N / z + N / z) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hratio _) hx.le
    _ = (2 / t ^ 4) * N := by
      unfold z
      field_simp
      ring
    _ < (c / (Real.log z) ^ 3) * N := mul_lt_mul_of_pos_right hfrac hN0
    _ = c * N / (Real.log z) ^ 3 := div_mul_eq_mul_div _ _ _

/-- A cutoff for the trivial estimate on the at most `k` remaining prime rows.
The survivor hypothesis may be used at exponent `b + 8` since it holds for
every fixed exponent. -/
theorem deletion_budget (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∃ z : ℝ, (k : ℝ) ≤ z ∧ 0 < z ∧
      (lengthAt (b + 8) z : ℝ) ≤ scale b k ∧
      (k : ℝ) * (1 + (lengthAt (b + 8) z : ℝ) / z) <
        c * (lengthAt (b + 8) z : ℝ) / (Real.log z) ^ 3 := by
  obtain ⟨z₀, hz₀⟩ := eventually_atTop.1 (cutoff_le_length (b + 8))
  have ht : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z₀),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      ht.eventually (eventually_ge_atTop 1),
      ht.eventually (eventually_gt_atTop (250 / c))] with k hk₀ hk ht1 ht2
  let z := (k : ℝ) * (Real.log k) ^ 4
  have hkz : (k : ℝ) ≤ z := le_mul_of_one_le_right hk.le (one_le_pow₀ ht1)
  have hzN := hz₀ z (hk₀.trans hkz)
  exact ⟨z, hkz, hk.trans_le hkz, length_upper hb hk (zero_lt_one.trans_le ht1) hkz,
    row_budget hk hc ht1 ht2 hzN⟩

end PrimeCover
