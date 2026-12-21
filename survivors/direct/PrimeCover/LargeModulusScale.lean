/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusMarking

@[expose] public section

/-! # Size of the modulus observed by a valid sample

Even the trivial count of primes up to w suffices for the cap Z².
The second factor of Z is reserved for every fixed pin of size ≤ K+1
together with all the coordinates selected by the sample.
-/
noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus
open Sampling NullModel SieveTree
open scoped Classical

def scale (z : ℝ) := Real.exp (Real.log z / Real.log (Real.log z))
def small (z : ℝ) := primesUpTo ⌊w z⌋₊

variable {K N : ℕ} {z ε : ℝ} {T S E I : Finset ℕ}

theorem small_prime (i : ℕ) (hi : i ∈ small z) : i.Prime :=
  (mem_filter.mp hi).2

theorem small_le (hw : 1 ≤ w z) (i : ℕ) (hi : i ∈ small z) : (i : ℝ) ≤ w z :=
  (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hi).1).2).trans
    (Nat.floor_le (zero_le_one.trans hw))

theorem small_disjoint (hw : 1 ≤ w z) (hE : ∀ i ∈ E, w z < (i : ℝ)) :
    Disjoint (small z) E :=
  disjoint_left.mpr fun i hi hi' => (hE i hi').not_ge (small_le hw i hi)

theorem modulus_le_scale (hz : 1 < z) (hw : 1 < w z)
    (hll : 1 ≤ Real.log (Real.log z)) (d : ℕ)
    (hT : ∀ i ∈ T, (i : ℝ) ≤ w z ^ d) (hc : ((d * T.card : ℕ) : ℝ) ≤ w z) :
    modulusProd T ≤ scale z := by
  have h₀ := zero_lt_one.trans hw
  have hlog := Real.log_pos hz
  have hw' : w z ≤ Real.log z := div_le_self hlog.le (one_le_pow₀ hll)
  have hl := Real.log_le_log h₀ hw'
  calc
    _ ≤ ∏ _ ∈ T, w z ^ d := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hT
    _ = w z ^ (d * T.card) := by rw [prod_const, pow_mul]
    _ ≤ scale z := by
      rw [scale, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      refine (mul_le_mul hc hl (Real.log_nonneg hw.le) h₀.le).trans_eq ?_
      have hll' := zero_lt_one.trans_le hll
      unfold w
      field_simp

theorem observed_scale (K : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ {E S I : Finset ℕ},
    (∀ i ∈ E, w z < (i : ℝ) ∧ (i : ℝ) ≤ w z ^ (K + 1)) →
    S ⊆ E → S.card ≤ K + 1 → I ⊆ E → (I.card : ℝ) ≤ w z ^ (7 / 8 : ℝ) →
      modulusProd (small z ∪ (S ∪ I)) ≤ scale z ^ 2 := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).comp tendsto_w_atTop
  filter_upwards [eventually_LargeAt K,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    ht.eventually_ge_atTop (((K : ℝ) + 1) * ((K : ℝ) + 2))] with z hz hll hh
  intro E S I hE hS hSc hI hIc
  have hw := hz.one_lt_w
  have h₀ := zero_lt_one.trans hw
  have hd := small_disjoint hw.le (fun i hi => (hE i (union_subset hS hI hi)).1)
  have hs : modulusProd (small z) ≤ scale z := by
    refine modulus_le_scale hz.one_lt hw hll 1
      (fun i hi => by simpa using small_le hw.le i hi) ?_
    have hc : (small z).card ≤ ⌊w z⌋₊ := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      rw [Nat.card_Icc]
      omega
    rw [one_mul]
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le h₀.le)
  have ht : modulusProd (S ∪ I) ≤ scale z := by
    refine modulus_le_scale hz.one_lt hw hll (K + 1)
      (fun i hi => (hE i (union_subset hS hI hi)).2) ?_
    have hc : ((S ∪ I).card : ℝ) ≤ (K : ℝ) + 1 + w z ^ (7/8 : ℝ) := by
      have hcard : ((S ∪ I).card : ℝ) ≤ ((S.card + I.card : ℕ) : ℝ) := Nat.cast_le.mpr (card_union_le S I)
      push_cast at hcard
      exact hcard.trans (add_le_add (by exact_mod_cast hSc) hIc)
    have hone := Real.one_le_rpow hw.le (by norm_num : (0 : ℝ) ≤ 7 / 8)
    have hc' : ((S ∪ I).card : ℝ) ≤ ((K : ℝ) + 2) * w z ^ (7/8 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg (α := ℝ) K)]
    change ((K : ℝ) + 1) * ((K : ℝ) + 2) ≤ w z ^ (1/8 : ℝ) at hh
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    refine (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ (K : ℝ) + 1)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ w z ^ (7 / 8 : ℝ))).trans_eq ?_
    rw [← Real.rpow_add h₀, show (1 : ℝ) / 8 + 7 / 8 = 1 by norm_num, Real.rpow_one]
  rw [modulusProd, prod_union hd, sq]
  exact mul_le_mul hs ht (prod_nonneg fun _ _ => Nat.cast_nonneg _) (Real.exp_pos _).le

end PrimeCover.LargeModulus
