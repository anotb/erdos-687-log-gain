/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelSignal
public import PrimeCover.Marks
public import PrimeCover.Euler

@[expose] public section

/-! # Arbitrary polynomial decay of the uniform comparison probabilities

The elementary reciprocal estimate, applied on a single band above
the sixteenth root of w, suffices here in place of asymptotic Mertens.
-/

open Finset Filter
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel
open scoped Classical Topology
open SieveTree

private theorem small_product {y : ℝ} (hy : 1 ≤ y) :
    1 / y ≤ ∏ p ∈ primesUpTo ⌊y⌋₊, (1 - 1 / (p : ℝ)) := by
  have hn : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have hp : (0 : ℝ) < ⌊y⌋₊ := Nat.cast_pos.mpr hn
  have hle := one_div_le_one_div_of_le hp (Nat.floor_le (zero_le_one.trans hy))
  rw [← integer_product _ hn] at hle
  refine hle.trans (prod_le_prod_of_subset_of_le_one₀ (filter_subset _ _) ?_ ?_)
  · intro i hi
    have hi' : (1 : ℝ) ≤ i := by
      exact_mod_cast (show 1 ≤ i from le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hi).1)
    exact sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one hi').trans (by simp))
  · intro i _ _
    exact sub_le_self _ (by positivity)

private theorem large_product {y : ℝ} (hy : 1 < y)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ y < p ∧ (p : ℝ) ≤ y ^ (15 + 1 : ℕ)) :
    1 / Real.exp 32 ^ 2 ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  have hs : (∏ p ∈ P, (1 + 1 / (p : ℝ))) ≤ Real.exp 32 := by
    refine (product_le_exp_sum P).trans (Real.exp_le_exp.mpr ?_)
    exact (band_reciprocal hy 15 P hP).trans_eq (by norm_num)
  have hf : 0 ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) :=
    prod_nonneg fun p hp => sub_nonneg.mpr (by
      have h := hy.trans (hP p hp).2.1
      exact (one_div_le_one_div_of_le zero_lt_one h.le).trans (by simp))
  rw [div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) hf)
  rw [← prod_pow, ← prod_mul_distrib]
  have hone : (1 : ℝ) = ∏ _ ∈ P, (1 : ℝ) := (prod_const_one).symm
  refine le_trans (le_of_eq hone) (prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_)
  have h : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
  have h0 : (0 : ℝ) < p := by linarith
  field_simp
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr h) h0.le]

/-- An elementary subpower bound sufficient to absorb the small-prime density. -/
theorem eventually_factor :
    ∀ᶠ z : ℝ in atTop, 1 / w z ^ (1 / 8 : ℝ) ≤ V₀ z := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_w_atTop
  filter_upwards [tendsto_w_atTop.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_ge_atTop (Real.exp 32 ^ 2))] with z hz hlarge
  let y := w z ^ (1 / 16 : ℝ)
  have hle : Real.exp 32 ^ 2 ≤ y := hlarge
  have hy : 1 < y := Real.one_lt_rpow hz (by norm_num)
  have hpow : y ^ (15 + 1 : ℕ) = w z := by
    unfold y
    rw [← Real.rpow_mul_natCast (zero_lt_one.trans hz).le]
    norm_num
  have hs : primesUpTo ⌊y⌋₊ ⊆ primesUpTo ⌊w z⌋₊ := by
    have hw : y ≤ w z := hpow ▸ (by
      simpa using (pow_le_pow_right₀ hy.le (by decide : 1 ≤ 15 + 1)))
    exact filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono hw))
  let P := primesUpTo ⌊w z⌋₊ \ primesUpTo ⌊y⌋₊
  have hP : ∀ p ∈ P, p.Prime ∧ y < p ∧ (p : ℝ) ≤ y ^ (15 + 1 : ℕ) := by
    intro p hp
    obtain ⟨h, hn⟩ := mem_sdiff.mp hp
    obtain ⟨hi, hpr⟩ := mem_filter.mp h
    refine ⟨hpr, ?_, hpow.symm ▸ ?_⟩
    · by_contra! hu
      exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor hu⟩, hpr⟩)
    · exact (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le (zero_lt_one.trans hz).le)
  have hy2 : y * y = w z ^ (1 / 8 : ℝ) := by
    unfold y
    rw [← Real.rpow_add (zero_lt_one.trans hz)]
    norm_num
  unfold V₀
  rw [← prod_sdiff hs, ← hy2, ← one_div_mul_one_div]
  have hlow := (one_div_le_one_div_of_le (by positivity) hle).trans (large_product hy P hP)
  exact mul_le_mul hlow (small_product hy.le) (by linarith [one_div_pos.mpr (zero_lt_one.trans hy)])
    ((one_div_pos.mpr (zero_lt_one.trans hy)).le.trans hlow)

variable {ε : ℝ}

private theorem eventual_gain (K h : ℕ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ E : Finset ℕ,
    (∀ p ∈ E, p.Prime ∧ w z < (p : ℝ) ∧ (p : ℝ) ≤ w z ^ (K + 1)) →
    12 * (2 ^ (h * (K + 1)) * ∏ i ∈ E, (1 + 1 / (i : ℝ))) /
      (ε * V₀ z * w z ^ (1 / 4 : ℝ)) ≤ 1 / w z ^ (1 / 16 : ℝ) := by
  obtain ⟨C, _, hC⟩ := product_bound K
  let D := 12 * (2 ^ (h * (K + 1)) * C) / ε
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_w_atTop
  filter_upwards [tendsto_w_atTop.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_ge_atTop D), hC, eventually_factor]
    with z hz hgain hzC hv
  intro E hE
  have hw := zero_lt_one.trans hz
  have hv₀ := V₀_pos z
  have hcost : 12 * (2 ^ (h * (K + 1)) * ∏ i ∈ E, (1 + 1 / (i : ℝ))) ≤
      ε * w z ^ (1 / 16 : ℝ) := by
    rw [mul_comm ε]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hzC E hE) (by positivity)) (by norm_num)).trans ?_
    exact (div_le_iff₀ hε).mp hgain
  calc
    _ ≤ (ε * w z ^ (1 / 16 : ℝ)) / (ε * (1 / w z ^ (1 / 8 : ℝ)) * w z ^ (1 / 4 : ℝ)) :=
      div_le_div₀ (by positivity) hcost (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hε.le) (by positivity))
    _ = _ := by
      rw [mul_assoc ε, mul_div_mul_left _ _ hε.ne', one_div (w z ^ (1 / 8 : ℝ)), ← Real.rpow_neg hw.le,
        ← Real.rpow_add hw, ← Real.rpow_sub hw, one_div (w z ^ (1 / 16 : ℝ)), ← Real.rpow_neg hw.le]
      norm_num

/-- For any fixed inverse power, sufficiently large cutoffs give that
bound for each pin, uniformly in the interval, subset and family. The
small-prime count hypothesis is used only at the empty pin. -/
theorem eventual_alarm (K M : ℕ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ {E S A : Finset ℕ} {N : ℕ} {F : Finset (Finset ℕ)},
    0 < N →
    (∀ i ∈ E, i.Prime ∧ w z < (i : ℝ) ∧ (i : ℝ) ≤ w z ^ (K + 1)) →
    S ⊆ E → A ⊆ range N → (∀ T ∈ F, T ⊆ E) → (∀ T ∈ F, T.card ≤ K+1) →
    (∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * w z ^ ((U.card : ℝ) / 4)) →
    (S = ∅ → |((A.card : ℝ) - N * V₀ z) * reciprocalSum F| ≤ ε / 4 * (N * V₀ z)) →
    (∑ a ∈ draws E, alarm E F S A N (w z) ε (V₀ z) (extend E a)) / modulusProd E ≤
      1 / w z ^ M := by
  let h := 16 * M
  have heven : Even h := ⟨8 * M, by unfold h; omega⟩
  filter_upwards [eventually_LargeAt K, eventual_gain K h hε] with z hz hgain
  intro E S A N F hN hE hS hA hF hm henv hs
  have hw := hz.one_lt_w
  have hw₀ := zero_lt_one.trans hw
  have hv := V₀_pos z
  have hpos : ∀ i ∈ E, w z < (i : ℝ) := fun i hi => (hE i hi).2.1
  have hp : ∀ i ∈ E, i.Prime := fun i hi => (hE i hi).1
  have hr : (1 / w z ^ (1 / 16 : ℝ)) ^ h = 1 / w z ^ M := by
    unfold h
    rw [one_div, pow_mul, inv_pow, ← Real.rpow_mul_natCast hw₀.le]
    norm_num
  refine le_trans ?_ (le_of_eq hr)
  by_cases hne : S = ∅
  · subst S
    exact (empty_alarm hw.le hN hv hε hpos hp hA hF hm henv heven (hs rfl)).trans
      (pow_le_pow_left₀ (by positivity) (hgain E hE) h)
  · refine (pinned_alarm hw.le hN hv hε hpos hp hS hne hF hm henv A h).trans ?_
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_
      (hgain (E \ S) (fun i hi => hE i (sdiff_subset hi)))) h
    have hn : (1 : ℝ) ≤ S.card := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr hne))
    have hs' : w z ^ (-(S.card : ℝ) / 4) ≤ 1 / w z ^ (1 / 4 : ℝ) := by
      rw [one_div, ← Real.rpow_neg hw₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hw.le (by linarith)
    conv_rhs => rw [← div_div, div_eq_mul_one_div]
    refine mul_le_mul ?_ hs' (by positivity) (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (by positivity)) (by positivity)

end NullModel

end PrimeCover.Sampling
