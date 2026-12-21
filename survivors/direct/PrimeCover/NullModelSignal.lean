/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelLaw

@[expose] public section

/-! # Explicit false-alarm probabilities for Detection.signal

The law averages the sampled subset with exactly the mass in the
detection lemma. The outside average is uniform over all large-prime
residue assignments. The set A surviving the small primes is held fixed.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel
open scoped Classical

variable {E S A : Finset ℕ} {w ε v : ℝ} {N h m : ℕ} {F : Finset (Finset ℕ)}

/-- Probability of a signal for fixed residues and every subset sampled
with the Bernoulli mass of the detection lemma. -/
def alarm (E : Finset ℕ) (F : Finset (Finset ℕ)) (S A : Finset ℕ)
    (N : ℕ) (w ε v : ℝ) (a : ℕ → ℕ) : ℝ :=
  eventMass E (sampleRate w) (signal F (row A a) (row (range N) a)
    S w ε (N * v) (reciprocalSum F))

/-- The average unpinned false-alarm bound under the sole additional
condition that the given small-prime count is close to its mean. -/
theorem empty_alarm (hw : 1 ≤ w) (hN : 0 < N) (hv : 0 < v) (hε : 0 < ε)
    (hE : ∀ i ∈ E, w < (i : ℝ)) (hp : ∀ i ∈ E, i.Prime)
    (hA : A ⊆ range N) (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (henv : ∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * w ^ ((U.card : ℝ) / 4))
    (heven : Even h)
    (hsmall : |((A.card : ℝ) - N * v) * reciprocalSum F| ≤ ε / 4 * (N * v)) :
    (∑ a ∈ draws E, alarm E F ∅ A N w ε v (extend E a)) / modulusProd E ≤
      (12 * (2 ^ (h * m) * ∏ i ∈ E, (1 + 1 / (i : ℝ))) /
        (ε * v * w ^ (1 / 4 : ℝ))) ^ h := by
  let D := fun a => signal F (row A a) (row (range N) a) ∅ w ε (N * v) (reciprocalSum F)
  unfold alarm
  rw [average_event E w D]
  refine le_trans ?_ (basic_tail hw hN hv hε hE hp hA hF hm henv heven hsmall)
  rw [sum_filter]
  refine sum_le_sum fun x _ => ?_
  have hd := density_nonneg hw hE x
  by_cases hs : D (reps E x) (picked E x)
  · have hh := hs.2
    simp only [ite_true, empty_estimator_eq hF] at hh
    rw [ite_eq_left hs, ite_eq_left hh]
  · rw [ite_eq_right hs]
    split <;> first | exact hd | exact le_rfl

/-- Fix the classes at S arbitrarily, keeping the original sample space.
Only observations outside S actually enter the sum. -/
theorem pinned_full (hw : 1 ≤ w) (hN : 0 < N) (hv : 0 < v) (hε : 0 < ε)
    (hE : ∀ i ∈ E, w < (i : ℝ)) (hp : ∀ i ∈ E, i.Prime)
    (hS : S ⊆ E) (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (henv : ∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * w ^ ((U.card : ℝ) / 4))
    (b : ℕ → ℕ) (h : ℕ) :
    (∑ x ∈ worlds E with ε / 4 * (N * v) * (∏ i ∈ S, pinWeight w i) <
        (∑ U ∈ remaining F S, count E w (hits (range N) b S) U x), density E w x) ≤
      (8 * (2 ^ (h * m) * ∏ i ∈ E \ S, (1 + 1 / (i : ℝ))) / (ε * v) *
        w ^ (-(S.card : ℝ) / 4)) ^ h := by
  let C := hits (range N) b S
  have hA : C ⊆ range N := filter_subset _ _
  have hcong : ∀ u ∈ C, ∀ v ∈ C, ∀ i ∈ S, u ≡ v [MOD i] := by
    intro u hu v hv i hi
    exact ((mem_filter.mp hu).2 i hi).symm.trans ((mem_filter.mp hv).2 i hi)
  have hsub (U) (hU : U ∈ remaining F S) : U ⊆ E \ S := by
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hU
    exact sdiff_subset_sdiff (hF T (mem_filter.mp ht).1) (Subset.refl S)
  have hcard (U) (hU : U ∈ remaining F S) : U.card ≤ m := by
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hU
    exact (card_le_card sdiff_subset).trans (hm T (mem_filter.mp ht).1)
  have hpr : ∀ i ∈ S ∪ (E \ S), i.Prime := fun i hi =>
    hp i (union_subset hS sdiff_subset hi)
  refine pinned_tail_of_fresh (obs := obs E) hw hN hv hε disjoint_sdiff_self_right
    (fun i hi => Nat.cast_pos.mpr (hpr i hi).pos)
    (fun x _ => density_nonneg hw hE x) (density_total hw hE) hsub hcard
    (fun T hT x _ => count_nonneg hw hE ((hsub T hT).trans sdiff_subset) C x)
    (fun T _ => count_reads E w C T) ?_ ?_
  · intro T hT U hu
    obtain ⟨V, hv, rfl⟩ := mem_image.mp hT
    obtain ⟨hv, hs⟩ := mem_filter.mp hv
    exact henv V hv _ (union_subset hs (hu.trans sdiff_subset))
  · intro W _ _ T hT
    have hP : ∀ i ∈ S ∪ (T ∩ W), i.Prime := fun i hi =>
      hpr i (union_subset_union (Subset.refl _) (inter_subset_left.trans (hsub T hT)) hi)
    exact ⟨candidates E C (T ∩ W), score E w (T \ W),
      (fun _ _ => (filter_subset _ _).trans hA), candidates_reads E C inter_subset_right,
      (fun x _ _ hu _ hv => candidates_modEq hP hcong x hu hv),
      (fun x _ => (count_restriction E T C W w x).le),
      (fun j _ _ _ hobs => fresh_mean hw hE (sdiff_subset.trans
        ((hsub T hT).trans sdiff_subset)) sdiff_disjoint j hobs)⟩

/-- The nonempty-pin event in exactly the distribution used by
Detection. The size restriction on the sample can only lower the
probability. The bound is independent of A. -/
theorem pinned_alarm (hw : 1 ≤ w) (hN : 0 < N) (hv : 0 < v) (hε : 0 < ε)
    (hE : ∀ i ∈ E, w < (i : ℝ)) (hp : ∀ i ∈ E, i.Prime)
    (hS : S ⊆ E) (hne : S ≠ ∅)
    (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (henv : ∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * w ^ ((U.card : ℝ) / 4))
    (A : Finset ℕ) (h : ℕ) :
    (∑ a ∈ draws E, alarm E F S A N w ε v (extend E a)) / modulusProd E ≤
      (8 * (2 ^ (h * m) * ∏ i ∈ E \ S, (1 + 1 / (i : ℝ))) / (ε * v) *
        w ^ (-(S.card : ℝ) / 4)) ^ h := by
  let D := fun a => signal F (row A a) (row (range N) a) S w ε (N * v) (reciprocalSum F)
  let G := fun x => if D (reps E x) (picked E x) then (1 : ℝ) else 0
  unfold alarm
  rw [average_event E w D]
  have hf : (∑ x ∈ worlds E, if D (reps E x) (picked E x) then density E w x else 0) =
      ∑ x ∈ worlds E, density E w x * G x := by
    simp only [G, mul_ite, mul_one, mul_zero]
  rw [hf]
  refine mix_bound hw hE S G ?_
  intro y _
  refine le_trans ?_ (pinned_full hw hN hv hε hE hp hS hF hm henv (reps E y) h)
  rw [sum_filter]
  refine sum_le_sum fun x _ => ?_
  let z : State E := fun i => if i.val ∈ S then y i else x i
  have hxy : ∀ i ∈ E \ S, obs E i x = obs E i z := by
    intro i hi
    obtain ⟨he, hn⟩ := mem_sdiff.mp hi
    simp [obs, z, he, hn]
  have hhit : hits (range N) (reps E z) S = hits (range N) (reps E y) S := by
    ext j
    simp only [hits, mem_filter]
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
    simp [reps, obs, z, hS hi, hi]
  change density E w x * G z ≤ _
  by_cases hs : D (reps E z) (picked E z)
  · have hh := hs.2
    rw [ite_eq_right hne, estimator_eq hF S _ w x z hxy, hhit] at hh
    unfold G
    rw [ite_eq_left hs, mul_one, ite_eq_left hh]
  · unfold G
    rw [ite_eq_right hs, mul_zero]
    split <;> first | exact density_nonneg hw hE x | exact le_rfl

end NullModel

end PrimeCover.Sampling
