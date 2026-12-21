/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Statement

@[expose] public section

/-! # Incidence sums in the sampling variance bound

A finite set `S` records the primes fixed before sampling. The weight `D F c S`
is the total mass of members of `F` containing those primes.
-/

namespace PrimeCover.Sampling

/-- Total weight of members of the family containing the pin `S`. -/
noncomputable def D (F : Finset (Finset ℕ)) (c : Finset ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ T ∈ F, if S ⊆ T then c T else 0

theorem D_eq_sum_filter (F : Finset (Finset ℕ)) (c : Finset ℕ → ℝ) (S : Finset ℕ) :
    D F c S = ∑ T ∈ F with S ⊆ T, c T :=
  (Finset.sum_filter (s := F) (fun T => S ⊆ T) c).symm

theorem D_nonneg {F : Finset (Finset ℕ)} {c : Finset ℕ → ℝ}
    (hc : ∀ T ∈ F, 0 ≤ c T) (S : Finset ℕ) : 0 ≤ D F c S := by
  rw [D_eq_sum_filter]
  exact Finset.sum_nonneg fun T hT => hc T (Finset.mem_filter.mp hT).1

variable {F A : Finset (Finset ℕ)} {c : Finset ℕ → ℝ}
  {S W : Finset ℕ} {m : ℕ}

/-- Exchange the two sums. A set `T` containing `S` contributes once for
each allowed subset of `T \ S`, hence at most `2 ^ (m - S.card)` times. -/
theorem sum_D_union_le (hc : ∀ T ∈ F, 0 ≤ c T) (hm : ∀ T ∈ F, T.card ≤ m)
    (hA : ∀ U ∈ A, Disjoint S U) :
    ∑ U ∈ A, D F c (S ∪ U) ≤ (2 : ℝ) ^ (m - S.card) * D F c S := by
  unfold D
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  by_cases hST : S ⊆ T
  · have hsub : (A.filter fun U => S ∪ U ⊆ T) ⊆ (T \ S).powerset := by
      intro U hU
      obtain ⟨hUA, hUT⟩ := Finset.mem_filter.mp hU
      apply Finset.mem_powerset.mpr
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨(Finset.union_subset_iff.mp hUT).2 hi,
        fun hiS => Finset.disjoint_left.mp (hA U hUA) hiS hi⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_powerset, Finset.card_sdiff_of_subset hST] at hcard
    have hbound := hcard.trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (hm T hT) S.card))
    rw [ite_eq_left hST, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hc T hT)
    exact_mod_cast hbound
  · rw [ite_eq_right hST, mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun _ _ =>
      ite_eq_right fun h => hST (Finset.union_subset_iff.mp h).1)

/-- The deterministic step of the variance estimate needs only a common
upper bound `L` on the normalized extension masses. -/
theorem variance_sum_le_of_bound (hc : ∀ T ∈ F, 0 ≤ c T) (hm : ∀ T ∈ F, T.card ≤ m)
    (hA : ∀ U ∈ A, Disjoint S U) {r : Finset ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ U ∈ A, D F c (S ∪ U) / r U ≤ L) :
    ∑ U ∈ A, D F c (S ∪ U) ^ 2 / r U ≤ (2 : ℝ) ^ m * L * D F c S := by
  have hs : ∑ U ∈ A, D F c (S ∪ U) ≤ (2 : ℝ) ^ m * D F c S :=
    (sum_D_union_le hc hm hA).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le m S.card)) (D_nonneg hc S))
  calc
    _ ≤ ∑ U ∈ A, L * D F c (S ∪ U) := by
      refine Finset.sum_le_sum fun U hU => ?_
      rw [sq, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (hD U hU) (D_nonneg hc _)
    _ = L * ∑ U ∈ A, D F c (S ∪ U) := (Finset.mul_sum ..).symm
    _ ≤ L * ((2 : ℝ) ^ m * D F c S) := mul_le_mul_of_nonneg_left hs hL
    _ = _ := by ac_rfl

variable {ρ g : ℕ → ℝ} {η M : ℝ}

/-- A nonempty extension costs a factor of at least one power of `η`. -/
theorem prod_extension_le {U : Finset ℕ} (hU : U.Nonempty) (hUW : U ⊆ W)
    (hρ : ∀ i ∈ W, 0 ≤ ρ i) (hg : ∀ i ∈ W, 0 ≤ g i)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hr : ∀ i ∈ W, g i ≤ η * ρ i) :
    (∏ i ∈ U, g i) ≤ η * ∏ i ∈ U, ρ i := by
  calc
    _ ≤ ∏ i ∈ U, η * ρ i := Finset.prod_le_prod₀
      (fun i hi => hg i (hUW hi)) (fun i hi => hr i (hUW hi))
    _ = η ^ U.card * ∏ i ∈ U, ρ i := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ η * ∏ i ∈ U, ρ i := by
      have hpow : η ^ U.card ≤ η ^ 1 :=
        pow_le_pow_of_le_one hη hη1 (Finset.card_pos.mpr hU)
      rw [pow_one] at hpow
      exact mul_le_mul_of_nonneg_right hpow
        (Finset.prod_nonneg fun i hi => hρ i (hUW hi))

/-- The second inequality of the sampling variance bound. The extension
mass bound follows from any common upper bound on the normalized masses. -/
theorem variance_sum_le (hc : ∀ T ∈ F, 0 ≤ c T) (hm : ∀ T ∈ F, T.card ≤ m)
    (hA : ∀ U ∈ A, U.Nonempty ∧ Disjoint S U) (hS : S ⊆ W)
    (hAW : ∀ U ∈ A, U ⊆ W)
    (hρ : ∀ i ∈ W, 0 ≤ ρ i) (hg : ∀ i ∈ W, 0 ≤ g i)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hr : ∀ i ∈ W, g i ≤ η * ρ i)
    (hM : 0 ≤ M) (hmax : ∀ V ⊆ W, D F c V ≤ M * ∏ i ∈ V, g i) :
    ∑ U ∈ A, D F c (S ∪ U) ^ 2 / (∏ i ∈ U, ρ i) ≤
      2 ^ m * η * M * (∏ i ∈ S, g i) * D F c S := by
  have hgS : 0 ≤ ∏ i ∈ S, g i := Finset.prod_nonneg fun i hi => hg i (hS hi)
  have hL := mul_nonneg (mul_nonneg hη hM) hgS
  have hbound : ∀ U ∈ A, D F c (S ∪ U) / (∏ i ∈ U, ρ i) ≤ η * M * ∏ i ∈ S, g i := by
    intro U hU
    have hUW := hAW U hU
    have hρU : 0 ≤ ∏ i ∈ U, ρ i := Finset.prod_nonneg fun i hi => hρ i (hUW hi)
    rcases hρU.eq_or_lt with heq | hpos
    · rw [← heq, div_zero]
      exact hL
    apply (div_le_iff₀ hpos).mpr
    refine (hmax _ (Finset.union_subset_iff.mpr ⟨hS, hUW⟩)).trans ?_
    rw [Finset.prod_union (hA U hU).2, ← mul_assoc]
    have hext := prod_extension_le (hA U hU).1 hUW hρ hg hη hη1 hr
    refine (mul_le_mul_of_nonneg_left hext (mul_nonneg hM hgS)).trans_eq ?_
    ac_rfl
  refine (variance_sum_le_of_bound hc hm (fun U hU => (hA U hU).2)
    (r := fun U => ∏ i ∈ U, ρ i) hL hbound).trans_eq ?_
  ac_rfl

/-- The normalized mass has a maximizing pin, chosen before any random draw.
The last inequality includes the empty pin. -/
theorem exists_max_ratio (hc : ∀ T ∈ F, 0 ≤ c T) (hg : ∀ i ∈ W, 0 < g i) :
    ∃ S ⊆ W, ∃ M : ℝ, 0 ≤ M ∧ D F c S = M * (∏ i ∈ S, g i) ∧
      ∀ V ⊆ W, D F c V ≤ M * ∏ i ∈ V, g i := by
  have hpos : ∀ V ⊆ W, 0 < ∏ i ∈ V, g i :=
    fun V hV => Finset.prod_pos fun i hi => hg i (hV hi)
  obtain ⟨S, hS, hbest⟩ := Finset.exists_max_image W.powerset
    (fun V => D F c V / (∏ i ∈ V, g i)) (Finset.powerset_nonempty W)
  have hSW := Finset.mem_powerset.mp hS
  refine ⟨S, hSW, D F c S / (∏ i ∈ S, g i),
    div_nonneg (D_nonneg hc S) (hpos S hSW).le,
    (div_mul_cancel₀ _ (hpos S hSW).ne').symm, ?_⟩
  intro V hV
  exact (div_le_iff₀ (hpos V hV)).mp (hbest V (Finset.mem_powerset.mpr hV))

/-- The Bernoulli inclusion probability in the paper. -/
noncomputable def sampleRate (w : ℝ) (i : ℕ) : ℝ := w ^ (3 / 4 : ℝ) / (i : ℝ)

/-- The per-prime factor in the normalization of a pin. -/
noncomputable def pinWeight (w : ℝ) (i : ℕ) : ℝ := w ^ (1 / 2 : ℝ) / (i : ℝ)

variable {w : ℝ}

theorem sampleRate_pos (hw : 1 ≤ w) {i : ℕ} (hi : w < (i : ℝ)) :
    0 < sampleRate w i := by
  have hw' : 0 < w := zero_lt_one.trans_le hw
  exact div_pos (Real.rpow_pos_of_pos hw' _) (hw'.trans hi)

theorem sampleRate_le_one (hw : 1 ≤ w) {i : ℕ} (hi : w < (i : ℝ)) :
    sampleRate w i ≤ 1 := by
  have hi' : 0 < (i : ℝ) := (zero_lt_one.trans_le hw).trans hi
  rw [sampleRate, div_le_iff₀ hi', one_mul]
  exact (Real.rpow_le_rpow_of_exponent_le hw (show (3 / 4 : ℝ) ≤ 1 by norm_num)).trans
    (by simpa using hi.le)

theorem pinWeight_pos (hw : 1 ≤ w) {i : ℕ} (hi : w < (i : ℝ)) :
    0 < pinWeight w i := by
  have hw' : 0 < w := zero_lt_one.trans_le hw
  exact div_pos (Real.rpow_pos_of_pos hw' _) (hw'.trans hi)

theorem prod_pinWeight (hw : 0 ≤ w) (V : Finset ℕ) :
    (∏ i ∈ V, pinWeight w i) = w ^ ((V.card : ℝ) / 2) / (∏ i ∈ V, (i : ℝ)) := by
  simp only [pinWeight, Finset.prod_div_distrib, Finset.prod_const, ← Real.rpow_mul_natCast hw]
  rw [show (1 / 2 : ℝ) * V.card = (V.card : ℝ) / 2 by ring]

theorem prod_sampleRate (hw : 0 ≤ w) (V : Finset ℕ) :
    (∏ i ∈ V, sampleRate w i) = w ^ (3 * (V.card : ℝ) / 4) / (∏ i ∈ V, (i : ℝ)) := by
  simp only [sampleRate, Finset.prod_div_distrib, Finset.prod_const, ← Real.rpow_mul_natCast hw]
  rw [show (3 / 4 : ℝ) * V.card = 3 * (V.card : ℝ) / 4 by ring]

theorem pinWeight_eq (hw : 1 ≤ w) (i : ℕ) :
    pinWeight w i = w ^ (-1 / 4 : ℝ) * sampleRate w i := by
  rw [pinWeight, sampleRate, ← mul_div_assoc,
    ← Real.rpow_add (zero_lt_one.trans_le hw), show (-1 / 4 + 3 / 4 : ℝ) = 1 / 2 by norm_num]

/-- The paper's bound with the explicit saving `w ^ (-1/4)`. -/
theorem sampling_sum_le (hw : 1 ≤ w) (hc : ∀ T ∈ F, 0 ≤ c T)
    (hm : ∀ T ∈ F, T.card ≤ m) (hA : ∀ U ∈ A, U.Nonempty ∧ Disjoint S U)
    (hS : S ⊆ W) (hAW : ∀ U ∈ A, U ⊆ W)
    (hM : 0 ≤ M) (hmax : ∀ V ⊆ W, D F c V ≤ M * ∏ i ∈ V, pinWeight w i) :
    ∑ U ∈ A, D F c (S ∪ U) ^ 2 / (∏ i ∈ U, sampleRate w i) ≤
      2 ^ m * w ^ (-1 / 4 : ℝ) * M * (∏ i ∈ S, pinWeight w i) * D F c S := by
  have hw' : 0 ≤ w := zero_le_one.trans hw
  exact variance_sum_le hc hm hA hS hAW
    (fun i _ => div_nonneg (Real.rpow_nonneg hw' _) (Nat.cast_nonneg i))
    (fun i _ => div_nonneg (Real.rpow_nonneg hw' _) (Nat.cast_nonneg i))
    (Real.rpow_nonneg hw' _) (Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num))
    (fun i _ => (pinWeight_eq hw i).le) hM hmax

/-- At a maximizing pin the overlap sum is bounded relative to the square
of the expectation. The same choice works for every family of extensions. -/
theorem exists_max_pin (hw : 1 ≤ w) (hW : ∀ i ∈ W, w < (i : ℝ))
    (hc : ∀ T ∈ F, 0 ≤ c T) (hm : ∀ T ∈ F, T.card ≤ m) :
    ∃ S ⊆ W, ∃ M : ℝ, 0 ≤ M ∧ D F c S = M * (∏ i ∈ S, pinWeight w i) ∧
      (∀ V ⊆ W, D F c V ≤ M * ∏ i ∈ V, pinWeight w i) ∧
      ∀ A : Finset (Finset ℕ), (∀ U ∈ A, U.Nonempty ∧ Disjoint S U) →
        (∀ U ∈ A, U ⊆ W) →
          ∑ U ∈ A, D F c (S ∪ U) ^ 2 / (∏ i ∈ U, sampleRate w i) ≤
            2 ^ m * w ^ (-1 / 4 : ℝ) * D F c S ^ 2 := by
  obtain ⟨S, hS, M, hM, hpeak, hmax⟩ :=
    exists_max_ratio hc (fun i hi => pinWeight_pos hw (hW i hi))
  refine ⟨S, hS, M, hM, hpeak, hmax, ?_⟩
  intro A hA hAW
  refine (sampling_sum_le hw hc hm hA hS hAW hM hmax).trans_eq ?_
  rw [mul_assoc _ M, ← hpeak, sq, mul_assoc]

end PrimeCover.Sampling
