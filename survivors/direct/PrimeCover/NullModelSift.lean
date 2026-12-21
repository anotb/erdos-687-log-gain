/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelPivot

@[expose] public section

/-! # Uniform power tails for the small-prime survivor count

At small-prime cutoff X = y^(8q), the earlier deterministic sieve
runs to y^8 and needs only N ≥ X. The remaining prime exposure has
a Laplace parameter y^4/(2N). The density is at least y^(-2) so
the concentration estimate absorbs every fixed power of X.
-/

open Finset Filter
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel
open scoped Classical Topology
open SieveTree

variable {y X η t : ℝ} {N : ℕ}

theorem small_gt_one (X : ℝ) : ∀ k ∈ small X, 1 < (k:ℝ) := by
  intro k hk
  exact_mod_cast (mem_filter.mp hk).2.one_lt

theorem loaded_start (hy : y ≤ X)
    (hstart : ∀ a : ℕ → ℕ, |((sift (small y) N a).card:ℝ) - N * factor y| ≤
      η * (N * factor y)) (x : State (small X)) :
    |loaded (small X) (small y) N x - N * factor X| ≤ η * (N * factor X) := by
  let r := ∏ k ∈ small X \ small y, (1 - 1 / (k:ℝ))
  have hr : 0 ≤ r := by
    refine prod_nonneg fun k hk => sub_nonneg.mpr ?_
    have hi := small_gt_one X k (mem_sdiff.mp hk).1
    exact (one_div_le_one_div_of_le zero_lt_one hi.le).trans (by simp)
  have heq : factor X = factor y * r := by
    rw [mul_comm]
    exact (prod_sdiff (small_mono hy)).symm
  change |(sift (small y) N (reps (small X) x)).card * r - _| ≤ _
  rw [heq, ← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg hr, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hstart _) hr

theorem sift_deviation (hy : y ≤ X)
    (hstart : ∀ a : ℕ → ℕ, |((sift (small y) N a).card:ℝ) - N * factor y| ≤
      η / 2 * (N * factor y))
    (hN : ∀ k ∈ small X \ small y, (k:ℝ) ≤ N)
    (ht : ∀ k ∈ small X \ small y, (2 * N * t) ^ 2 ≤ (k:ℝ)) (ht0 : 0 ≤ t) :
    ((draws (small X)).filter fun a =>
      η * (N * factor X) < |((sift (small X) N (extend (small X) a)).card:ℝ) -
        N * factor X|).card / modulusProd (small X) ≤
      2 * Real.exp ((∑ k ∈ small X \ small y, 1/(k:ℝ)) - t * (η / 2 * (N * factor X))) := by
  have he := small_gt_one X
  rw [uniform_event (small X)
    (fun a => η * (N * factor X) < |((sift (small X) N a).card:ℝ) - N * factor X|)]
  refine le_trans ?_ (loaded_deviation he (small_mono hy) hN ht ht0 _)
  refine sum_le_sum fun x _ => ?_
  have hx := density_nonneg le_rfl he x
  split
  next h =>
    have ha := loaded_start hy hstart x
    have hb := abs_sub_le (loaded (small X) (small X) N x)
      (loaded (small X) (small y) N x) (N * factor X)
    have ht' : loaded (small X) (small X) N x =
        (sift (small X) N (reps (small X) x)).card := by simp [loaded]
    rw [ht'] at hb
    rw [ite_eq_left (by rw [ht']; linarith)]
  next => split <;> first | assumption | rfl

theorem sift_power (hs : Interior.InputSieve) (hη : 0 < η) (M : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, X ≤ N →
    ((draws (small X)).filter fun a =>
      η * (N * factor X) < |((sift (small X) N (extend (small X) a)).card:ℝ) -
        N * factor X|).card / modulusProd (small X) ≤ 1 / X ^ M := by
  obtain ⟨q, hq, hq'⟩ := early_sift hs (show 0 < η/2 by positivity)
  let m := 8*q
  have hm : 0 < m := Nat.mul_pos (by decide) hq
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let Y := fun X : ℝ => X ^ (1/(m:ℝ))
  have ht : Tendsto Y atTop atTop := tendsto_rpow_atTop (one_div_pos.mpr hm')
  have h8 := (tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0) (α := ℝ)).comp ht
  let C := 2 * ((q:ℝ) + 1)
  filter_upwards [eventually_gt_atTop 1,
    ht.eventually (eventually_gt_atTop 1), h8.eventually hq',
    ht.eventually (factor_lower_root m hm),
    ht.eventually (exp_decay (show 0 < η/4 by positivity) C (m*M))]
    with X hX hy hstart hlow hdecay
  intro N hN
  let y := Y X
  change 1 < y at hy
  have hy₀ := zero_lt_one.trans hy
  have heq : X = y^m := by
    unfold y Y
    rw [← Real.rpow_mul_natCast (zero_lt_one.trans hX).le,
      one_div_mul_cancel hm'.ne', Real.rpow_one]
  have heq' : X = (y^8)^q := by rw [← pow_mul]; exact heq
  have h8' : 1 < y ^ 8 := one_lt_pow₀ hy (by decide)
  have h8X : y ^ 8 ≤ X :=
    (show y^8 ≤ (y^8)^q by simpa using pow_le_pow_right₀ h8'.le hq).trans heq'.ge
  have hband := small_band h8' heq'
  have hn := (zero_lt_one.trans hX).trans_le hN
  let t := y^4 / (2 * (N:ℝ))
  have ht₀ : 0 ≤ t := by unfold t; positivity
  have hsq : (2 * N * t)^2 = y^8 := by
    unfold t
    rw [mul_div_cancel₀ _ (by positivity : 2 * (N:ℝ) ≠ 0), ← pow_mul]
  have hh : ∀ k ∈ small X \ small (y^8), (k:ℝ) ≤ N := by
    intro k hk
    exact (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hk).1).1).2).trans
      ((Nat.floor_le (zero_le_one.trans hX.le)).trans hN)
  have hg : ∀ k ∈ small X \ small (y^8), (2 * N * t)^2 ≤ (k:ℝ) := by
    rw [hsq]
    exact fun k hk => (hband k hk).2.1.le
  refine (sift_deviation h8X (hstart N (heq'.ge.trans hN)) hh hg ht₀).trans ?_
  have hsum := band_reciprocal h8' q _ hband
  have hfactor : 1 / y^2 ≤ factor X := by rw [heq]; exact hlow
  have hgain : η / 4 * y ≤ t * (η / 2 * (N * factor X)) := by
    calc
      _ ≤ η / 4 * y^2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = t * (η / 2 * (N * (1/y^2))) := by unfold t; field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hfactor hn.le) (by positivity)) ht₀
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub hsum hgain))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [heq, ← pow_mul]
  exact hdecay

end NullModel

end PrimeCover.Sampling
