/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelJoint

@[expose] public section

/-! # Second moments of the basic estimator under the comparison law

Only the count of the small-prime mask affects the conditional mean.
The contribution of very inaccurate masks is negligible by the
fourth-power probability bound, even with the trivial bound N on
their size.
-/

open Finset Filter
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel
open scoped Classical
open SieveTree LargeModulus

variable {E B A : Finset ℕ} {z ε η : ℝ} {N K : ℕ} {F : Finset (Finset ℕ)}

def basicValue (B : Finset ℕ) (N : ℕ) (F : Finset (Finset ℕ)) (w : ℝ)
    (I : Finset ℕ) (a b : ℕ → ℕ) : ℝ :=
  estimator F (row (positions B N a) b) (sampleRate w) ∅ I

def pinValue (S : Finset ℕ) (N : ℕ) (F : Finset (Finset ℕ)) (w : ℝ)
    (I : Finset ℕ) (b : ℕ → ℕ) : ℝ :=
  estimator F (row (range N) b) (sampleRate w) S I

theorem eventual_scale (C : ℝ) (hη : 0 < η) :
    ∀ᶠ z : ℝ in atTop, C / w z ^ (1 / 4 : ℝ) ≤ η * V₀ z := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp tendsto_w_atTop
  filter_upwards [tendsto_w_atTop.eventually (eventually_gt_atTop 1),
    eventually_factor, ht.eventually (eventually_ge_atTop (C / η))] with z hz hv hc
  have hw₀ := zero_lt_one.trans hz
  let y := w z ^ (1/8:ℝ)
  have hy : 0 < y := Real.rpow_pos_of_pos hw₀ _
  have hy2 : w z ^ (1/4:ℝ) = y * y := by
    unfold y
    rw [← Real.rpow_add hw₀]
    norm_num
  rw [hy2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hη.le)
  change C / (y*y) ≤ η * (1/y)
  field_simp
  exact (div_le_iff₀ hη).mp hc

theorem factor_le_one (z : ℝ) : V₀ z ≤ 1 := by
  have h (i) (hi : i ∈ small (w z)) : 0 ≤ 1 - 1/(i:ℝ) :=
    sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one
      (small_gt_one _ i hi).le).trans (by simp))
  exact (prod_le_prod₀ h (fun i _ =>
    sub_le_self 1 (show 0 ≤ 1/(i:ℝ) by positivity))).trans (by simp)

theorem mask_second (hs : Interior.InputSieve) (K : ℕ) (hη : 0 < η) :
    ∀ᶠ z : ℝ in atTop, ∀ {E : Finset ℕ} {N : ℕ} {F : Finset (Finset ℕ)},
    w z ≤ N →
    (∀ i ∈ E, i.Prime ∧ w z < (i : ℝ) ∧ (i : ℝ) ≤ w z ^ (K + 1)) →
    (∀ T ∈ F, T ⊆ E) →
    mean (small (w z)) (fun a =>
      ((((positions (small (w z)) N a).card:ℝ) - N * V₀ z) * reciprocalSum F)^2) ≤
      2 * (η * (N * V₀ z))^2 := by
  obtain ⟨C,hc,hC⟩ := product_bound K
  filter_upwards [eventual_positions hs K 4 (show 0 < 4*η by positivity), hC,
    tendsto_w_atTop.eventually (eventually_ge_atTop 1),
    tendsto_w_atTop.eventually (eventually_ge_atTop (C/η))] with z hpos hz hw hcη
  intro E N F hN hE hF
  have hw₀ := zero_lt_one.trans_le hw
  have hv := V₀_pos z
  have hF₀ : 0 ≤ reciprocalSum F := sum_nonneg fun _ _ => by positivity
  have hr := (reciprocalSum_le hF).trans (hz E hE)
  let g := fun a => (((positions (small (w z)) N a).card:ℝ) - N * V₀ z) * reciprocalSum F
  let D := fun a => η * (N * V₀ z) < |g a|
  have hprob : ((draws (small (w z))).filter fun a => D (extend (small (w z)) a)).card /
      modulusProd (small (w z)) ≤ 1 / w z ^ 4 := by
    have h := hpos hN hE hF
    rw [show 4 * η / 4 = η by ring] at h
    exact h
  have hp : ∀ i ∈ small (w z), i.Prime := fun _ hi => (mem_filter.mp hi).2
  refine (mean_exception hp D _ (sq_nonneg (η * (N * V₀ z))) (R := ((N:ℝ)*C)^2)
    ?_ ?_).trans ?_
  · intro a _
    rw [← sq_abs, abs_mul, abs_of_nonneg hF₀]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul ?_ hr hF₀ (Nat.cast_nonneg _)) _
    have hcard : ((positions (small (w z)) N (extend (small (w z)) a)).card:ℝ) ≤ N := by
      exact_mod_cast (card_le_card (filter_subset _ _) : (positions (small (w z)) N
        (extend (small (w z)) a)).card ≤ (range N).card).trans (card_range _).le
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans hcard,
      (sub_le_self _ (by positivity)).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (factor_le_one z))⟩
  · intro a _ hg
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hg) _
  · rw [two_mul]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right hprob (sq_nonneg _)).trans ?_)
    have h : C / w z ^ 2 ≤ η * V₀ z := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (euler_lower hw) hη.le)
      field_simp
      exact (div_le_iff₀ hη).mp hcη
    calc
      _ = ((N:ℝ) * (C / w z ^ 2))^2 := by ring
      _ ≤ _ := by
        rw [mul_left_comm η]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) 2

theorem conditional_second (hw : 1 ≤ w z)
    (hE : ∀ i ∈ E, w z < (i:ℝ)) (hp : ∀ i ∈ E, i.Prime)
    (hA : A ⊆ range N) (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ K+1)
    (henv : ∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * w z ^ ((U.card : ℝ) / 4))
    (hcost : 3 * N * (2 ^ (2 * (K+1)) * ∏ i ∈ E, (1 + 1 / (i:ℝ))) /
      w z ^ (1/4:ℝ) ≤ η * (N * V₀ z)) :
    (∑ x ∈ worlds E, density E (w z) x *
      (estimator F (row A (reps E x)) (sampleRate (w z)) ∅ (picked E x) -
        N * V₀ z * reciprocalSum F)^2) ≤
    2 * (η * (N * V₀ z))^2 + 2 * (((A.card:ℝ) - N * V₀ z) * reciprocalSum F)^2 := by
  have hw₀ := zero_lt_one.trans_le hw
  have hcent := (centered hw hE hp hA hF hm henv (show Even 2 by decide)).trans
    (pow_le_pow_left₀ (by positivity) hcost 2)
  let d := ((A.card:ℝ) - N * V₀ z) * reciprocalSum F
  let g := fun x => (∑ T ∈ F, count E (w z) A T x) - A.card * reciprocalSum F
  calc
    _ ≤ ∑ x ∈ worlds E, (2 * (density E (w z) x * |g x|^2) +
        density E (w z) x * (2*d^2)) := by
      refine sum_le_sum fun x _ => ?_
      rw [empty_estimator_eq hF, mul_left_comm (2:ℝ), ← mul_add, sq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (density_nonneg hw hE x)
      have heq : (∑ T ∈ F, count E (w z) A T x) - N * V₀ z * reciprocalSum F = g x + d := by
        unfold g d
        ring
      rw [heq]
      nlinarith [sq_nonneg (g x - d)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_mul, density_total hw hE, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hcent zero_le_two) le_rfl

/-- Relative second moment less than any prescribed positive constant.
Averaging is over the entire sample space, including invalid samples. -/
theorem basic_second (hs : Interior.InputSieve) (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z : ℝ in atTop, ∀ {E : Finset ℕ} {N : ℕ} {F : Finset (Finset ℕ)},
    w z ≤ N →
    (∀ i ∈ E, i.Prime ∧ w z < (i : ℝ) ∧ (i : ℝ) ≤ w z ^ (K + 1)) →
    (∀ T ∈ F, T ⊆ E) → (∀ T ∈ F, T.card ≤ K+1) →
    (∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * w z ^ ((U.card : ℝ) / 4)) →
      joint (small (w z)) E (w z) (fun I a b =>
        (basicValue (small (w z)) N F (w z) I a b - N * V₀ z * reciprocalSum F)^2) ≤
        δ * (N * V₀ z)^2 := by
  obtain ⟨C,hc,hC⟩ := product_bound K
  let η := Real.sqrt (δ/6)
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hsq : η ^ 2 = δ/6 := Real.sq_sqrt (by positivity)
  filter_upwards [mask_second hs K hη, hC, tendsto_w_atTop.eventually (eventually_ge_atTop 1),
    eventual_scale (3 * (2 ^ (2*(K+1)) * C)) hη] with z hmask hprod hw hscale
  intro E N F hN hE hF hm henv
  let d := fun a => (((positions (small (w z)) N a).card:ℝ) - N * V₀ z) * reciprocalSum F
  have hcost : 3 * N * (2 ^ (2 * (K+1)) * ∏ i ∈ E, (1 + 1 / (i:ℝ))) /
      w z ^ (1/4:ℝ) ≤ η * (N * V₀ z) := by
    have hz := zero_lt_one.trans_le hw
    calc
      _ ≤ 3 * N * (2 ^ (2 * (K+1)) * C) / w z ^ (1/4:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hprod E hE) (by positivity)) (by positivity))
            (by positivity)
      _ = N * (3 * (2 ^ (2*(K+1)) * C) / w z ^ (1/4:ℝ)) := by ring
      _ ≤ _ := by rw [mul_left_comm η]; exact mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)
  have hp : ∀ i ∈ small (w z), i.Prime := fun _ hi => (mem_filter.mp hi).2
  rw [joint_eq]
  calc
    _ ≤ mean (small (w z)) (fun a => 2 * (η * (N * V₀ z))^2 + 2 * (d a)^2) := by
      refine mean_mono _ fun a _ => ?_
      exact conditional_second hw (fun i hi => (hE i hi).2.1) (fun i hi => (hE i hi).1)
        (filter_subset _ _) hF hm henv hcost
    _ = 2 * (η * (N * V₀ z))^2 + 2 * mean (small (w z)) (fun a => (d a)^2) := by
      unfold mean
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, draws_card, add_div,
        mul_div_cancel_left₀ _ (modulus_pos hp).ne', ← mul_sum, mul_div_assoc]
    _ ≤ 2 * (η * (N * V₀ z))^2 + 2 * (2 * (η * (N * V₀ z))^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmask hN hE hF) zero_le_two)
    _ = _ := by rw [mul_pow η, hsq]; ring

end NullModel

end PrimeCover.Sampling
