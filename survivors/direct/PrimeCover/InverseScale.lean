/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SampleSlopes
public import PrimeCover.HistoryBridge
public import Mathlib.NumberTheory.Primorial

@[expose] public section

/-! # One scale for the whole observation modulus

Use the primorial estimate for the fixed small primes. This reserves enough
space for both the selected sample and its possible pin, with no restriction
on their overlap.
-/
noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus.Slopes
open SieveTree Sampling

private theorem pow_le_scale {z : ℝ} (hz : 1 < z) (hw : 1 < w z)
    (hll : 1 ≤ Real.log (Real.log z)) {n : ℕ} (hn : (n:ℝ) ≤ w z) :
    w z ^ n ≤ scale z := by
  have h₀ := zero_lt_one.trans hw
  have hw' : w z ≤ Real.log z := div_le_self (Real.log_pos hz).le (one_le_pow₀ hll)
  have hl := Real.log_le_log h₀ hw'
  rw [scale, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  refine (mul_le_mul hn hl (Real.log_nonneg hw.le) h₀.le).trans_eq ?_
  have hll' := zero_lt_one.trans_le hll
  unfold w
  field_simp

private theorem small_sq {z : ℝ} (hz : 1 < z) (hw : 16 ≤ w z)
    (hll : 1 ≤ Real.log (Real.log z)) : modulusProd (small z) ^ 2 ≤ scale z := by
  have hw' : 1 < w z := by linarith
  have h : modulusProd (small z) ≤ (4:ℝ)^⌊w z⌋₊ := by
    rw [modulusProd,small,primesUpTo_eq_primesLE, ← Nat.cast_prod, ← primorial_eq_prod_primesLE]
    exact_mod_cast primorial_le_four_pow ⌊w z⌋₊
  refine (pow_le_pow_left₀ (modulus_pos (small_prime (z := z))).le h 2).trans ?_
  rw [← pow_mul, mul_comm, pow_mul]
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ (4:ℝ)^2)
    (by norm_num; exact hw : (4:ℝ)^2 ≤ w z) _).trans
    (pow_le_scale hz hw' hll (Nat.floor_le (zero_lt_one.trans hw').le))

theorem sample_scale (K : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ {E S I : Finset ℕ},
    (∀ i ∈ E, w z < (i : ℝ) ∧ (i : ℝ) ≤ w z ^ (K + 1)) →
    S ⊆ E → S.card ≤ K + 1 → I ⊆ E → (I.card : ℝ) ≤ w z ^ (7 / 8 : ℝ) →
      modulusProd (small z ∪ (S ∪ I)) ≤ scale z := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).comp tendsto_w_atTop
  filter_upwards [eventually_LargeAt K,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    tendsto_w_atTop.eventually_ge_atTop 16,
    ht.eventually_ge_atTop (2*((K : ℝ) + 1) * ((K : ℝ) + 2))] with z hz hll hw16 hh
  intro E S I hE hS hSc hI hIc
  have hw := hz.one_lt_w
  have h₀ := zero_lt_one.trans hw
  have hd := small_disjoint hw.le (fun i hi => (hE i (union_subset hS hI hi)).1)
  have hs := small_sq hz.one_lt hw16 hll
  have ht : modulusProd (S ∪ I) ^ 2 ≤ scale z := by
    have ht' : modulusProd (S ∪ I) ≤ ∏ _ ∈ S ∪ I, w z ^ (K+1) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i hi =>
        (hE i (union_subset hS hI hi)).2
    rw [prod_const, ← pow_mul] at ht'
    refine (pow_le_pow_left₀ (prod_nonneg fun _ _ => Nat.cast_nonneg _) ht' 2).trans ?_
    rw [← pow_mul, mul_comm, ← mul_assoc]
    apply pow_le_scale hz.one_lt hw hll
    have hc : ((S ∪ I).card : ℝ) ≤ (K : ℝ) + 1 + w z ^ (7/8 : ℝ) := by
      have hcard : ((S ∪ I).card : ℝ) ≤ ((S.card + I.card : ℕ) : ℝ) := Nat.cast_le.mpr (card_union_le S I)
      push_cast at hcard
      exact hcard.trans (add_le_add (by exact_mod_cast hSc) hIc)
    have hone := Real.one_le_rpow hw.le (by norm_num : (0 : ℝ) ≤ 7 / 8)
    have hc' : ((S ∪ I).card : ℝ) ≤ ((K : ℝ) + 2) * w z ^ (7/8 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg (α := ℝ) K)]
    change 2*((K : ℝ) + 1) * ((K : ℝ) + 2) ≤ w z ^ (1/8 : ℝ) at hh
    push_cast
    refine (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 2*((K : ℝ) + 1))).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ w z ^ (7 / 8 : ℝ))).trans_eq ?_
    rw [← Real.rpow_add h₀, show (1 : ℝ) / 8 + 7 / 8 = 1 by norm_num, Real.rpow_one]
  have hpos : 0 < scale z := Real.exp_pos _
  have hsq : (modulusProd (small z ∪ (S ∪ I)))^2 ≤ (scale z)^2 := by
    rw [modulusProd,prod_union hd,mul_pow,sq (scale z)]
    exact mul_le_mul hs ht (sq_nonneg _) hpos.le
  exact le_of_sq_le_sq hsq hpos.le

end PrimeCover.LargeModulus.Slopes
