/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Covariance

@[expose] public section

/-! # Detection of a discrepancy in a finite family

For arbitrary nonnegative counts `c` and majorants `cplus`, the choice
of the pin precedes the sample. The estimate accounts for invalid samples
under the original independent law. For the basic test we take half the
discrepancy itself as the radius. This covers both a vanishing count
and an arbitrarily large count.
-/

noncomputable section
open Finset
namespace PrimeCover.Sampling

variable {E S : Finset ℕ} {F : Finset (Finset ℕ)} {c cplus : Finset ℕ → ℝ}
  {ρ : ℕ → ℝ} {w ε μ Λ : ℝ} {m : ℕ}

/-- Probability of a predicate of the independent sample. -/
def eventMass (E : Finset ℕ) (ρ : ℕ → ℝ) (A : Finset ℕ → Prop) : ℝ := by
  classical
  exact ∑ I ∈ E.powerset, if A I then mass E ρ I else 0

theorem mean_sample_size (E : Finset ℕ) (ρ : ℕ → ℝ) :
    (∑ I ∈ E.powerset, mass E ρ I * (I.card : ℝ)) = ∑ i ∈ E, ρ i := by
  calc
    _ = ∑ I ∈ E.powerset, ∑ i ∈ E,
        if ({i} : Finset ℕ) ⊆ I then mass E ρ I else 0 := by
      refine sum_congr rfl fun I hI => ?_
      have hsub := mem_powerset.mp hI
      have hf : E.filter (fun i => i ∈ I) = I := by
        ext i
        exact mem_filter.trans ⟨And.right, fun h => ⟨hsub h, h⟩⟩
      simp_rw [singleton_subset_iff]
      rw [← sum_filter, hf, sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      simpa using mass_contains ρ (singleton_subset_iff.mpr hi)

theorem mass_oversize_le {B : ℝ} (hρ : ∀ i ∈ E, 0 ≤ ρ i ∧ ρ i ≤ 1) (hB : 0 < B) :
    eventMass E ρ (fun I => B < (I.card : ℝ)) ≤ (∑ i ∈ E, ρ i) / B := by
  classical
  rw [← mean_sample_size E ρ, le_div_iff₀ hB, eventMass, sum_mul]
  refine sum_le_sum fun I hI => ?_
  have hp := mass_nonneg (mem_powerset.mp hI) hρ
  by_cases hi : B < (I.card : ℝ)
  · rw [ite_eq_left hi]
    exact mul_le_mul_of_nonneg_left hi.le hp
  · rw [ite_eq_right hi, zero_mul]
    exact mul_nonneg hp (Nat.cast_nonneg _)

theorem invalid_sample_le (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ)) :
    eventMass E (sampleRate w) (fun I => w ^ (7 / 8 : ℝ) < (I.card : ℝ)) ≤
      w ^ (-1 / 8 : ℝ) * ∑ i ∈ E, 1 / (i : ℝ) := by
  have hw0 := zero_lt_one.trans_le hw
  have hρ : ∀ i ∈ E, 0 ≤ sampleRate w i ∧ sampleRate w i ≤ 1 :=
    fun i hi => ⟨(sampleRate_pos hw (hE i hi)).le, sampleRate_le_one hw (hE i hi)⟩
  refine (mass_oversize_le hρ (Real.rpow_pos_of_pos hw0 (7 / 8 : ℝ))).trans_eq ?_
  rw [show (-1 / 8 : ℝ) = 3 / 4 - 7 / 8 by norm_num, Real.rpow_sub hw0,
    div_eq_mul_inv, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [sampleRate, div_eq_mul_inv, one_mul]
  ac_rfl

private theorem mass_cover (A B C : Finset ℕ → Prop)
    (hρ : ∀ i ∈ E, 0 ≤ ρ i ∧ ρ i ≤ 1) (h : ∀ I ∈ E.powerset, A I ∨ B I ∨ C I) :
    1 ≤ eventMass E ρ A + eventMass E ρ B + eventMass E ρ C := by
  classical
  rw [← mass_total E ρ, eventMass, eventMass, eventMass, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun I hI => ?_
  have hp := mass_nonneg (mem_powerset.mp hI) hρ
  have hI' := h I hI
  split_ifs <;> first | linarith | tauto

/-- The signal includes the sample size test. At the empty pin, compare the
estimate with the reference value. At a nonempty pin, use the larger counts. -/
def signal (F : Finset (Finset ℕ)) (c cplus : Finset ℕ → ℝ) (S : Finset ℕ)
    (w ε μ Λ : ℝ) (I : Finset ℕ) : Prop :=
  (I.card : ℝ) ≤ w ^ (7 / 8 : ℝ) ∧
    if S = ∅ then ε * μ / 2 < |estimator F c (sampleRate w) ∅ I - μ * Λ|
    else ε / 4 * μ * (∏ i ∈ S, pinWeight w i) < estimator F cplus (sampleRate w) S I

private theorem mass_signal_lower {t d : ℝ}
    (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ)) (ht : 0 < t)
    (hv : samplingVariance F c (sampleRate w) S E ≤ d * t ^ 2)
    (hs : ∀ I ∈ E.powerset, (I.card : ℝ) ≤ w ^ (7 / 8 : ℝ) →
      |estimator F c (sampleRate w) S I - D F c S| < t → signal F c cplus S w ε μ Λ I) :
    1 - (w ^ (-1 / 8 : ℝ) * (∑ i ∈ E, 1 / (i : ℝ)) + d) ≤
      eventMass E (sampleRate w) (signal F c cplus S w ε μ Λ) := by
  classical
  have hρ : ∀ i ∈ E, 0 ≤ sampleRate w i ∧ sampleRate w i ≤ 1 :=
    fun i hi => ⟨(sampleRate_pos hw (hE i hi)).le, sampleRate_le_one hw (hE i hi)⟩
  let bad := fun I => t ≤ |estimator F c (sampleRate w) S I - D F c S|
  have hbad : eventMass E (sampleRate w) bad ≤ d := by
    have heq : eventMass E (sampleRate w) bad =
        deviationMass F c (sampleRate w) S E t := by
      rw [deviationMass, sum_filter, eventMass]
    rw [heq]
    exact (sampling_chebyshev hρ ht).trans ((div_le_iff₀ (pow_pos ht 2)).mpr hv)
  have hcov := mass_cover (fun I => w ^ (7 / 8 : ℝ) < (I.card : ℝ)) bad
    (signal F c cplus S w ε μ Λ) hρ (by
      intro I hI
      by_cases hi : w ^ (7 / 8 : ℝ) < (I.card : ℝ)
      · exact Or.inl hi
      by_cases hb : bad I
      · exact Or.inr (Or.inl hb)
      exact Or.inr (Or.inr (hs I hI (le_of_not_gt hi) (lt_of_not_ge hb))))
  exact sub_le_iff_le_add'.mpr (hcov.trans
    (add_le_add_left (add_le_add (invalid_sample_le hw hE) hbad) _))

theorem estimator_mono (S I : Finset ℕ) (hF : ∀ T ∈ F, T ⊆ E)
    (hρ : ∀ i ∈ E, 0 < ρ i) (hplus : ∀ T ∈ F, c T ≤ cplus T) :
    estimator F c ρ S I ≤ estimator F cplus ρ S I := by
  refine sum_le_sum fun T hT => mul_le_mul_of_nonneg_right ?_ ?_
  · by_cases hS : S ⊆ T
    · simpa [pinned, hS] using hplus T hT
    · simp [pinned, hS]
  · unfold sampleWeight
    split
    · exact div_nonneg zero_le_one (prod_nonneg fun i hi =>
        (hρ i (hF T hT (mem_sdiff.mp hi).1)).le)
    · exact le_rfl

/-- A discrepancy is detected either at the basic test or by one nonempty
pin chosen before sampling. The reference factor may be any nonnegative real. -/
theorem detection_with_reference (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ))
    (hc : ∀ T ∈ F, 0 ≤ c T) (hplus : ∀ T ∈ F, c T ≤ cplus T)
    (hFne : F.Nonempty) (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (hε : 0 < ε) (hμ : 0 < μ) (hΛ : 0 ≤ Λ) (hgap : ε * μ < |D F c ∅ - μ * Λ|) :
    ∃ S : Finset ℕ, (∃ T ∈ F, S ⊆ T) ∧
      1 - (w ^ (-1 / 8 : ℝ) * (∑ i ∈ E, 1 / (i : ℝ)) +
           4 * (2 ^ m * w ^ (-1 / 4 : ℝ)) * (1 + Λ / ε) ^ 2) ≤
        eventMass E (sampleRate w) (signal F c cplus S w ε μ Λ) := by
  let R := 2 ^ m * w ^ (-1 / 4 : ℝ)
  let L := 1 + Λ / ε
  have hw₀ := zero_lt_one.trans_le hw
  have hR : 0 ≤ R := by
    unfold R
    positivity
  have hL : 1 ≤ L := le_add_of_nonneg_right (div_nonneg hΛ hε.le)
  have hρ : ∀ i ∈ E, 0 < sampleRate w i := fun i hi => sampleRate_pos hw (hE i hi)
  obtain ⟨S, hS, M, hM, hpeak, hmax, hrelative⟩ := exists_max_pin hw hE hc hm
  by_cases hp : S ≠ ∅ ∧ ε * μ / 2 ≤ M
  · -- Large maximum at a nonempty pin.
    have hG : 0 < ∏ i ∈ S, pinWeight w i :=
      prod_pos fun i hi => pinWeight_pos hw (hE i (hS hi))
    have hD : 0 < D F c S := by
      rw [hpeak]
      exact mul_pos ((half_pos (mul_pos hε hμ)).trans_le hp.2) hG
    have hpin : ∃ T ∈ F, S ⊆ T := by
      have hD' := hD.ne'
      rw [D_eq_sum_filter] at hD'
      obtain ⟨T, hT, _⟩ := exists_ne_zero_of_sum_ne_zero hD'
      exact ⟨T, mem_filter.mp hT⟩
    refine ⟨S, hpin, mass_signal_lower hw hE (half_pos hD) ?_ ?_⟩
    · calc
        _ ≤ R * D F c S ^ 2 :=
          (variance_le_overlaps hc hF hρ).trans
            (hrelative (overlaps E S) (fun _ h => (mem_overlaps.mp h).2)
              (fun _ h => (mem_overlaps.mp h).1))
        _ ≤ R * D F c S ^ 2 * L ^ 2 :=
          le_mul_of_one_le_right (mul_nonneg hR (sq_nonneg _)) (one_le_pow₀ hL)
        _ = _ := by
          unfold R L
          ring
    · intro I _ hvalid hgood
      refine ⟨hvalid, ?_⟩
      rw [ite_eq_right hp.1]
      have hthreshold : ε / 4 * μ * (∏ i ∈ S, pinWeight w i) ≤ D F c S / 2 := by
        rw [hpeak]
        linarith [mul_le_mul_of_nonneg_right hp.2 hG.le]
      have hle := estimator_mono S I hF hρ hplus
      linarith only [hthreshold, hle, (abs_lt.mp hgood).1]
  · -- Use half the discrepancy as the radius, even when C is large or zero.
    let δ := |D F c ∅ - μ * Λ|
    have hδ : 0 < δ := (mul_pos hε hμ).trans hgap
    have hC : D F c ∅ ≤ M := by simpa using hmax ∅ (empty_subset E)
    have hMd : M ≤ L * δ := by
      by_cases h : S = ∅
      · subst S
        rw [prod_empty, mul_one] at hpeak
        have hμΛ : μ * Λ ≤ (Λ / ε) * δ := by
          calc
            _ = (Λ / ε) * (ε * μ) := by field_simp
            _ ≤ (Λ / ε) * δ := mul_le_mul_of_nonneg_left hgap.le (div_nonneg hΛ hε.le)
        have hδ' : D F c ∅ - μ * Λ ≤ δ := le_abs_self _
        unfold L
        linarith only [hδ', hμΛ, hpeak]
      · have hsmall : M < ε * μ / 2 := lt_of_not_ge fun hbig => hp ⟨h, hbig⟩
        refine le_trans ?_ (le_mul_of_one_le_left hδ.le hL)
        exact hsmall.le.trans ((half_le_self (mul_pos hε hμ).le).trans hgap.le)
    obtain ⟨T, hT⟩ := hFne
    refine ⟨∅, ⟨T, hT, empty_subset T⟩, mass_signal_lower hw hE (half_pos hδ) ?_ ?_⟩
    · have hbase := sampling_variance_bound hw hE hc hF hm (empty_subset E) hM hmax
      rw [prod_empty, mul_one] at hbase
      calc
        _ ≤ R * M * D F c ∅ := hbase
        _ ≤ R * M * M := mul_le_mul_of_nonneg_left hC (mul_nonneg hR hM)
        _ = R * M ^ 2 := by ring
        _ ≤ R * (L * δ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hMd 2) hR
        _ = _ := by
          unfold R L
          ring
    · intro I _ hvalid hgood
      refine ⟨hvalid, ?_⟩
      rw [ite_eq_left rfl]
      have htri := abs_sub_le (D F c ∅) (estimator F c (sampleRate w) ∅ I) (μ * Λ)
      rw [abs_sub_comm (D F c ∅) (estimator F c (sampleRate w) ∅ I)] at htri
      unfold δ at hgood
      linarith only [hgap, hgood, htri]

/-- Reciprocal-product factor in the reference count at a frozen depth. -/
def reciprocalSum (F : Finset (Finset ℕ)) : ℝ :=
  ∑ T ∈ F, 1 / (∏ i ∈ T, (i : ℝ))

/-- Finite detection lemma with the paper's reference factor, both signal
thresholds, and the explicit failure probability including oversized samples.
The sample space E is any finite set containing all the sets in F. -/
theorem detection (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ))
    (hc : ∀ T ∈ F, 0 ≤ c T) (hplus : ∀ T ∈ F, c T ≤ cplus T)
    (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (hε : 0 < ε) (hμ : 0 < μ)
    (hgap : ε * μ < |(∑ T ∈ F, c T) - μ * reciprocalSum F|) :
    ∃ S : Finset ℕ, (∃ T ∈ F, S ⊆ T) ∧
      1 - (w ^ (-1 / 8 : ℝ) * (∑ i ∈ E, 1 / (i : ℝ)) +
           4 * (2 ^ m * w ^ (-1 / 4 : ℝ)) * (1 + reciprocalSum F / ε) ^ 2) ≤
        eventMass E (sampleRate w) (signal F c cplus S w ε μ (reciprocalSum F)) := by
  have hFne : F.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    subst F
    simp [reciprocalSum] at hgap
    exact (mul_pos hε hμ).not_gt hgap
  have hΛ : 0 ≤ reciprocalSum F :=
    sum_nonneg fun T _ => div_nonneg zero_le_one
      (prod_nonneg fun i _ => Nat.cast_nonneg i)
  exact detection_with_reference hw hE hc hplus hFne hF hm hε hμ hΛ (by simpa [D] using hgap)

end PrimeCover.Sampling
