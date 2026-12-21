/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Variance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Sampling with independent Bernoulli inclusion probabilities

Outcomes are subsets of a finite ground set `E`. We compute their masses
directly, including the probabilities of simultaneous inclusions. The
two variance inequalities use no distributional assumptions on the
coefficients `c`. Positivity of the rates suffices for the algebraic
identities, and rates at most one make every outcome mass nonnegative.
-/

noncomputable section
open Finset
namespace PrimeCover.Sampling

/-- Probability of observing exactly the subset `I` of the finite set `E`. -/
def mass (E : Finset ℕ) (ρ : ℕ → ℝ) (I : Finset ℕ) : ℝ :=
  (∏ i ∈ I, ρ i) * ∏ i ∈ E \ I, (1 - ρ i)

/-- In the product measure, containing a given set costs exactly its probability product. -/
theorem mass_contains {E U : Finset ℕ} (ρ : ℕ → ℝ) (hU : U ⊆ E) :
    (∑ I ∈ E.powerset, if U ⊆ I then mass E ρ I else 0) = ∏ i ∈ U, ρ i := by
  let g := fun i => if i ∈ U then (0 : ℝ) else 1 - ρ i
  calc
    _ = ∑ I ∈ E.powerset, (∏ i ∈ I, ρ i) * ∏ i ∈ E \ I, g i := by
      refine sum_congr rfl fun I _ => ?_
      by_cases h : U ⊆ I
      · rw [ite_eq_left h, mass]
        congr 1
        refine prod_congr rfl fun i hi => ?_
        exact (ite_eq_right (fun hiU => (mem_sdiff.mp hi).2 (h hiU))).symm
      · obtain ⟨i, hiU, hiI⟩ := Finset.not_subset.mp h
        have hi : i ∈ E \ I := mem_sdiff.mpr ⟨hU hiU, hiI⟩
        have hzero : (∏ j ∈ E \ I, g j) = 0 :=
          prod_eq_zero hi (ite_eq_left hiU)
        rw [ite_eq_right h, hzero, mul_zero]
    _ = ∏ i ∈ E, (ρ i + g i) := (prod_add ρ g E).symm
    _ = ∏ i ∈ U, (ρ i + g i) := by
      symm
      refine prod_subset hU fun i _ hi => ?_
      simp [g, hi]
    _ = _ := prod_congr rfl fun i hi => by simp [g, hi]

theorem mass_total (E : Finset ℕ) (ρ : ℕ → ℝ) :
    (∑ I ∈ E.powerset, mass E ρ I) = 1 := by
  simpa using mass_contains ρ (empty_subset E)

theorem mass_nonneg {E I : Finset ℕ} {ρ : ℕ → ℝ} (hI : I ⊆ E)
    (hρ : ∀ i ∈ E, 0 ≤ ρ i ∧ ρ i ≤ 1) : 0 ≤ mass E ρ I := by
  exact mul_nonneg (prod_nonneg fun i hi => (hρ i (hI hi)).1)
    (prod_nonneg fun i hi => sub_nonneg.mpr (hρ i (mem_sdiff.mp hi).1).2)

/-- Inverse probability weight for the event that the sample includes `U`. -/
def sampleWeight (ρ : ℕ → ℝ) (U I : Finset ℕ) : ℝ :=
  if U ⊆ I then 1 / (∏ i ∈ U, ρ i) else 0

variable {E U V S : Finset ℕ} {ρ : ℕ → ℝ}

theorem weight_mean (hρ : ∀ i ∈ E, 0 < ρ i) (hU : U ⊆ E) :
    (∑ I ∈ E.powerset, mass E ρ I * sampleWeight ρ U I) = 1 := by
  have hpos : 0 < ∏ i ∈ U, ρ i := prod_pos fun i hi => hρ i (hU hi)
  calc
    _ = (∑ I ∈ E.powerset, if U ⊆ I then mass E ρ I else 0) *
        (1 / (∏ i ∈ U, ρ i)) := by
      rw [sum_mul]
      refine sum_congr rfl fun I _ => ?_
      by_cases h : U ⊆ I <;> simp [h, sampleWeight]
    _ = 1 := by
      rw [mass_contains ρ hU]
      field_simp

theorem weight_product_mean (hρ : ∀ i ∈ E, 0 < ρ i) (hU : U ⊆ E) (hV : V ⊆ E) :
    (∑ I ∈ E.powerset, mass E ρ I * (sampleWeight ρ U I * sampleWeight ρ V I)) =
      1 / (∏ i ∈ U ∩ V, ρ i) := by
  have hpos : 0 < ∏ i ∈ U ∪ V, ρ i :=
    prod_pos fun i hi => hρ i (union_subset hU hV hi)
  calc
    _ = (∑ I ∈ E.powerset, if U ∪ V ⊆ I then mass E ρ I else 0) *
        (1 / ((∏ i ∈ U, ρ i) * ∏ i ∈ V, ρ i)) := by
      rw [sum_mul]
      refine sum_congr rfl fun I _ => ?_
      by_cases h : U ⊆ I <;> by_cases h' : V ⊆ I <;>
        simp [sampleWeight, union_subset_iff, h, h', mul_comm]
    _ = _ := by
      rw [mass_contains ρ (union_subset hU hV), ← prod_union_inter]
      field_simp

theorem weight_covariance (hρ : ∀ i ∈ E, 0 < ρ i) (hU : U ⊆ E) (hV : V ⊆ E) :
    (∑ I ∈ E.powerset, mass E ρ I *
        ((sampleWeight ρ U I - 1) * (sampleWeight ρ V I - 1))) =
      1 / (∏ i ∈ U ∩ V, ρ i) - 1 := by
  calc
    _ = ∑ I ∈ E.powerset,
        (mass E ρ I * (sampleWeight ρ U I * sampleWeight ρ V I) -
          mass E ρ I * sampleWeight ρ U I -
          mass E ρ I * sampleWeight ρ V I + mass E ρ I) := by
      refine sum_congr rfl fun I _ => ?_
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, weight_product_mean hρ hU hV,
        weight_mean hρ hU, weight_mean hρ hV, mass_total, sub_add_cancel]

/-- Contribution to the incidence sum before the independent sample is drawn. -/
def pinned (c : Finset ℕ → ℝ) (S T : Finset ℕ) : ℝ := if S ⊆ T then c T else 0

/-- The random estimate of the incidence sum. Primes in the pin are never sampled twice. -/
def estimator (F : Finset (Finset ℕ)) (c : Finset ℕ → ℝ) (ρ : ℕ → ℝ)
    (S I : Finset ℕ) : ℝ :=
  ∑ T ∈ F, pinned c S T * sampleWeight ρ (T \ S) I

/-- The second moment of the error under the Bernoulli law on subsets of E. -/
def samplingVariance (F : Finset (Finset ℕ)) (c : Finset ℕ → ℝ) (ρ : ℕ → ℝ)
    (S E : Finset ℕ) : ℝ :=
  ∑ I ∈ E.powerset, mass E ρ I * (estimator F c ρ S I - D F c S) ^ 2

variable {F A : Finset (Finset ℕ)} {c : Finset ℕ → ℝ}

theorem estimator_mean (c : Finset ℕ → ℝ) (S : Finset ℕ)
    (hF : ∀ T ∈ F, T ⊆ E) (hρ : ∀ i ∈ E, 0 < ρ i) :
    (∑ I ∈ E.powerset, mass E ρ I * estimator F c ρ S I) = D F c S := by
  unfold estimator
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  have hTS : T \ S ⊆ E := sdiff_subset.trans (hF T hT)
  calc
    _ = pinned c S T * ∑ I ∈ E.powerset, mass E ρ I * sampleWeight ρ (T \ S) I := by
      rw [mul_sum]
      refine sum_congr rfl fun I _ => ?_
      ring
    _ = _ := by rw [weight_mean hρ hTS, mul_one, pinned]

/-- Each common index outside the pin contributes its inverse inclusion factor. -/
theorem variance_eq_covariance (c : Finset ℕ → ℝ) (S : Finset ℕ)
    (hF : ∀ T ∈ F, T ⊆ E) (hρ : ∀ i ∈ E, 0 < ρ i) :
    samplingVariance F c ρ S E =
      ∑ T ∈ F, ∑ V ∈ F, pinned c S T * pinned c S V *
        (1 / (∏ i ∈ (T ∩ V) \ S, ρ i) - 1) := by
  have hcent (I : Finset ℕ) : estimator F c ρ S I - D F c S =
      ∑ T ∈ F, pinned c S T * (sampleWeight ρ (T \ S) I - 1) := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, estimator, D, pinned]
  unfold samplingVariance
  simp_rw [hcent, sq, sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [sum_comm]
  refine sum_congr rfl fun V hV => ?_
  have hTS : T \ S ⊆ E := sdiff_subset.trans (hF T hT)
  have hVS : V \ S ⊆ E := sdiff_subset.trans (hF V hV)
  have hint : (T ∩ V) \ S = (T \ S) ∩ (V \ S) := by
    ext i
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [hint, ← weight_covariance hρ hTS hVS, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  ring

private theorem pinned_nonneg {T : Finset ℕ} (hc : 0 ≤ c T) (S : Finset ℕ) :
    0 ≤ pinned c S T := by
  unfold pinned
  split <;> simp_all

/-- The term of the upper sum indexed by the full overlap covers the pair. -/
private theorem pair_le_overlaps {T V : Finset ℕ} (hT : 0 ≤ c T) (hV : 0 ≤ c V)
    (hA : ∀ U ⊆ T \ S, U.Nonempty → U ∈ A)
    (hAE : ∀ U ∈ A, U ⊆ E) (hρ : ∀ i ∈ E, 0 < ρ i) :
    pinned c S T * pinned c S V * (1 / (∏ i ∈ (T ∩ V) \ S, ρ i) - 1) ≤
      ∑ U ∈ A, pinned c (S ∪ U) T * pinned c (S ∪ U) V / (∏ i ∈ U, ρ i) := by
  have hnonneg (U) (hU : U ∈ A) :
      0 ≤ pinned c (S ∪ U) T * pinned c (S ∪ U) V / (∏ i ∈ U, ρ i) :=
    div_nonneg (mul_nonneg (pinned_nonneg hT _) (pinned_nonneg hV _))
      (prod_nonneg fun i hi => (hρ i (hAE U hU hi)).le)
  let J := (T ∩ V) \ S
  by_cases hJ : J = ∅
  · have hz : (T ∩ V) \ S = ∅ := hJ
    rw [hz, prod_empty, div_one, sub_self, mul_zero]
    exact sum_nonneg hnonneg
  have hJT : J ⊆ T := sdiff_subset.trans inter_subset_left
  have hJV : J ⊆ V := sdiff_subset.trans inter_subset_right
  have hJS : J ⊆ T \ S := by
    intro i hi
    exact mem_sdiff.mpr ⟨hJT hi, (mem_sdiff.mp hi).2⟩
  have hJA := hA J hJS (nonempty_iff_ne_empty.mpr hJ)
  refine le_trans ?_ (single_le_sum hnonneg hJA)
  have ht : pinned c (S ∪ J) T = pinned c S T := by simp [pinned, union_subset_iff, hJT]
  have hv : pinned c (S ∪ J) V = pinned c S V := by simp [pinned, union_subset_iff, hJV]
  rw [ht, hv, mul_sub, mul_one, ← mul_div_assoc, mul_one]
  exact sub_le_self _ (mul_nonneg (pinned_nonneg hT _) (pinned_nonneg hV _))

/-- The variance is at most the sum over nonempty overlaps outside the pin.
It suffices for A to contain all such overlaps, so the same estimate works
for a larger index set supported on E. -/
theorem variance_le_overlap_sum (hc : ∀ T ∈ F, 0 ≤ c T) (hF : ∀ T ∈ F, T ⊆ E)
    (hA : ∀ T ∈ F, ∀ U ⊆ T \ S, U.Nonempty → U ∈ A)
    (hAE : ∀ U ∈ A, U ⊆ E) (hρ : ∀ i ∈ E, 0 < ρ i) :
    samplingVariance F c ρ S E ≤ ∑ U ∈ A, D F c (S ∪ U) ^ 2 / (∏ i ∈ U, ρ i) := by
  rw [variance_eq_covariance c S hF hρ]
  calc
    _ ≤ ∑ T ∈ F, ∑ V ∈ F, ∑ U ∈ A,
        pinned c (S ∪ U) T * pinned c (S ∪ U) V / (∏ i ∈ U, ρ i) :=
      sum_le_sum fun T hT => sum_le_sum fun V hV =>
        pair_le_overlaps (hc T hT) (hc V hV) (hA T hT) hAE hρ
    _ = ∑ U ∈ A, ∑ T ∈ F, ∑ V ∈ F,
        pinned c (S ∪ U) T * pinned c (S ∪ U) V / (∏ i ∈ U, ρ i) := by
      conv_lhs =>
        arg 2
        ext T
        rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun U _ => ?_
      simp_rw [D, sq, sum_mul_sum, div_eq_mul_inv, sum_mul, pinned]

/-- All possible nonempty overlaps, independent of the family and its weights. -/
def overlaps (E S : Finset ℕ) : Finset (Finset ℕ) :=
  E.powerset.filter fun U => U.Nonempty ∧ Disjoint S U

@[simp]
theorem mem_overlaps : U ∈ overlaps E S ↔ U ⊆ E ∧ U.Nonempty ∧ Disjoint S U := by
  simp [overlaps]

/-- The first variance inequality for the full set of eligible overlaps. -/
theorem variance_le_overlaps (hc : ∀ T ∈ F, 0 ≤ c T) (hF : ∀ T ∈ F, T ⊆ E)
    (hρ : ∀ i ∈ E, 0 < ρ i) :
    samplingVariance F c ρ S E ≤
      ∑ U ∈ overlaps E S, D F c (S ∪ U) ^ 2 / (∏ i ∈ U, ρ i) := by
  refine variance_le_overlap_sum hc hF ?_ (fun _ h => (mem_overlaps.mp h).1) hρ
  intro T hT U hU hUne
  refine mem_overlaps.mpr ⟨hU.trans (sdiff_subset.trans (hF T hT)), hUne, ?_⟩
  exact Finset.disjoint_left.mpr fun i hiS hiU => (mem_sdiff.mp (hU hiU)).2 hiS

/-- Both steps together. A single bound on all normalized masses suffices. -/
theorem variance_bound {m : ℕ} {g : ℕ → ℝ} {η M : ℝ}
    (hc : ∀ T ∈ F, 0 ≤ c T) (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (hS : S ⊆ E) (hρ : ∀ i ∈ E, 0 < ρ i) (hg : ∀ i ∈ E, 0 ≤ g i)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hr : ∀ i ∈ E, g i ≤ η * ρ i)
    (hM : 0 ≤ M) (hmax : ∀ V ⊆ E, D F c V ≤ M * ∏ i ∈ V, g i) :
    samplingVariance F c ρ S E ≤ 2 ^ m * η * M * (∏ i ∈ S, g i) * D F c S := by
  refine (variance_le_overlaps hc hF hρ).trans ?_
  exact variance_sum_le hc hm (fun _ h => (mem_overlaps.mp h).2) hS
    (fun _ h => (mem_overlaps.mp h).1) (fun i hi => (hρ i hi).le) hg hη hη1 hr hM hmax

variable {w : ℝ} {m : ℕ}

/-- The variance estimate at the rates used in the paper. -/
theorem sampling_variance_bound {M : ℝ} (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ))
    (hc : ∀ T ∈ F, 0 ≤ c T) (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (hS : S ⊆ E) (hM : 0 ≤ M) (hmax : ∀ V ⊆ E, D F c V ≤ M * ∏ i ∈ V, pinWeight w i) :
    samplingVariance F c (sampleRate w) S E ≤
      2 ^ m * w ^ (-1 / 4 : ℝ) * M * (∏ i ∈ S, pinWeight w i) * D F c S := by
  refine (variance_le_overlaps hc hF fun i hi => sampleRate_pos hw (hE i hi)).trans ?_
  exact sampling_sum_le hw hc hm (fun _ h => (mem_overlaps.mp h).2) hS
    (fun _ h => (mem_overlaps.mp h).1) hM hmax

/-- Include equality at the threshold so that the complementary estimate is strict. -/
def deviationMass (F : Finset (Finset ℕ)) (c : Finset ℕ → ℝ) (ρ : ℕ → ℝ)
    (S E : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ I ∈ E.powerset with t ≤ |estimator F c ρ S I - D F c S|, mass E ρ I

theorem sampling_chebyshev {t : ℝ} (hρ : ∀ i ∈ E, 0 ≤ ρ i ∧ ρ i ≤ 1) (ht : 0 < t) :
    deviationMass F c ρ S E t ≤ samplingVariance F c ρ S E / t ^ 2 := by
  rw [le_div_iff₀ (pow_pos ht 2), deviationMass, sum_filter, sum_mul]
  refine sum_le_sum fun I hI => ?_
  have hmass := mass_nonneg (mem_powerset.mp hI) hρ
  by_cases h : t ≤ |estimator F c ρ S I - D F c S|
  · rw [ite_eq_left h]
    refine mul_le_mul_of_nonneg_left ?_ hmass
    simpa only [sq_abs] using pow_le_pow_left₀ ht.le h 2
  · rw [ite_eq_right h, zero_mul]
    exact mul_nonneg hmass (sq_nonneg _)

theorem sampling_chebyshev_half (hρ : ∀ i ∈ E, 0 ≤ ρ i ∧ ρ i ≤ 1) (hD : 0 < D F c S) :
    deviationMass F c ρ S E (D F c S / 2) ≤ 4 * samplingVariance F c ρ S E / D F c S ^ 2 := by
  refine (sampling_chebyshev hρ (half_pos hD)).trans_eq ?_
  field_simp
  norm_num

/-- Choose the pin before sampling. Positive total mass ensures that each
maximizing pin has positive expectation, allowing a relative error estimate. -/
theorem exists_max_pin_concentration (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ))
    (hc : ∀ T ∈ F, 0 ≤ c T) (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (htotal : 0 < D F c ∅) :
    ∃ S ⊆ E, ∃ M : ℝ, 0 < M ∧ D F c S = M * (∏ i ∈ S, pinWeight w i) ∧
      (∀ V ⊆ E, D F c V ≤ M * ∏ i ∈ V, pinWeight w i) ∧
      0 < D F c S ∧
      deviationMass F c (sampleRate w) S E (D F c S / 2) ≤
        4 * (2 ^ m * w ^ (-1 / 4 : ℝ)) := by
  obtain ⟨S, hS, M, _, hpeak, hmax, hbound⟩ := exists_max_pin hw hE hc hm
  have hMpos : 0 < M := by
    simpa using htotal.trans_le (hmax ∅ (empty_subset E))
  have hD : 0 < D F c S := by
    rw [hpeak]
    exact mul_pos hMpos (prod_pos fun i hi => pinWeight_pos hw (hE i (hS hi)))
  refine ⟨S, hS, M, hMpos, hpeak, hmax, hD, ?_⟩
  have hρ : ∀ i ∈ E, 0 ≤ sampleRate w i ∧ sampleRate w i ≤ 1 :=
    fun i hi => ⟨(sampleRate_pos hw (hE i hi)).le, sampleRate_le_one hw (hE i hi)⟩
  have hv : samplingVariance F c (sampleRate w) S E ≤
      2 ^ m * w ^ (-1 / 4 : ℝ) * D F c S ^ 2 :=
    (variance_le_overlaps hc hF (fun i hi => sampleRate_pos hw (hE i hi))).trans
      (hbound (overlaps E S) (fun _ h => (mem_overlaps.mp h).2)
        (fun _ h => (mem_overlaps.mp h).1))
  refine (sampling_chebyshev_half hρ hD).trans ?_
  rw [div_le_iff₀ (pow_pos hD 2), mul_assoc (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

end PrimeCover.Sampling
