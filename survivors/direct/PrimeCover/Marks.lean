/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Boundary
public import PrimeCover.Detection

@[expose] public section

/-! # From arithmetic errors at a cut to sample marks

All assignments in this file are fixed before the Bernoulli trial. Only the
extra prime coordinates are sampled. The two counts use the same initial
progression, with the small prime restrictions removed in the pinned test.
-/
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace PrimeCover.SieveTree

variable {K m : ℕ} {a z μ ε : ℝ} {f : ℕ → ℕ} {v : Node}

def rowCount (A : Finset ℕ) (f : ℕ → ℕ) (T : Finset ℕ) : ℝ :=
  (A.filter fun x => ∀ p ∈ T, x ≡ f p [MOD p]).card

def largeHits (N : ℕ) (f : ℕ → ℕ) (v : Node) : Finset ℕ :=
  (Icc 1 N).filter fun x => ∀ p ∈ v.path.prod.primeFactors, x ≡ f p [MOD p]

theorem Included.points_sub_large {N : ℕ} (h : Included f z N v) :
    v.points ⊆ largeHits N f v := by
  rw [h.points_eq]
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩

def IsMarked (E : Finset ℕ) (F : Finset (Finset ℕ)) (z ε μ : ℝ)
    (c d : Finset ℕ → ℝ) : Prop :=
  ∃ S : Finset ℕ, (∃ T ∈ F, S ⊆ T) ∧ 1 / 2 ≤
    Sampling.eventMass E (Sampling.sampleRate (w z))
      (Sampling.signal F c d S (w z) ε μ (Sampling.reciprocalSum F))

def Mark (K : ℕ) (a z ε : ℝ) (f : ℕ → ℕ) (v : Node) : Prop :=
  ∃ m : ℕ, m ≤ K + 1 ∧
    IsMarked v.available (family f z m v) z ε (sieveMass a z v)
      (rowCount v.points f) (rowCount (largeHits (lengthAt a z) f v) f)

theorem reciprocalSum_le {E : Finset ℕ} {F : Finset (Finset ℕ)}
    (hF : ∀ T ∈ F, T ⊆ E) :
    Sampling.reciprocalSum F ≤ ∏ p ∈ E, (1 + 1 / (p : ℝ)) := by
  have hs : F ⊆ E.powerset := fun T hT => mem_powerset.mpr (hF T hT)
  rw [prod_one_add]
  simp only [Sampling.reciprocalSum, prod_div_distrib, prod_const_one]
  exact sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)

private theorem failure_small (K : ℕ) (ε C D : ℝ) :
    ∀ᶠ z : ℝ in atTop, w z ^ (-1 / 8 : ℝ) * C +
      4 * (2 ^ (K+1) * w z ^ (-1 / 4 : ℝ)) * (1 + D / ε) ^ 2 < 1/2 := by
  have h8 : Tendsto (fun z => w z ^ (-1 / 8 : ℝ)) atTop (𝓝 0) := by
    rw [neg_div]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/8)).comp tendsto_w_atTop
  have h4 : Tendsto (fun z => w z ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
    rw [neg_div]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp tendsto_w_atTop
  have h := (h8.mul_const C).add
    (((h4.const_mul (2 ^ (K+1) : ℝ)).const_mul 4).mul_const ((1 + D / ε) ^ 2))
  simp only [mul_zero, zero_mul, add_zero] at h
  exact h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))

/-- Valid signals have conditional probability at least one half for
some set of pins chosen before sampling, uniformly in all count arrays. -/
theorem eventual_mark (K : ℕ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ {E : Finset ℕ} {F : Finset (Finset ℕ)}
      {c d : Finset ℕ → ℝ} {μ : ℝ},
    (∀ p ∈ E, p.Prime ∧ w z < (p : ℝ) ∧ (p : ℝ) ≤ w z ^ (K + 1)) →
    (∀ T ∈ F, T ⊆ E) → (∀ T ∈ F, T.card ≤ K+1) →
    (∀ T ∈ F, 0 ≤ c T) → (∀ T ∈ F, c T ≤ d T) → 0 < μ →
    ε * μ < |(∑ T ∈ F, c T) - μ * Sampling.reciprocalSum F| →
    IsMarked E F z ε μ c d := by
  obtain ⟨C, _, hC⟩ := reciprocal_bound K
  obtain ⟨D, _, hD⟩ := product_bound K
  filter_upwards [eventually_LargeAt K, hC, hD, failure_small K ε C D]
    with z hz hcZ hdZ hsmall
  intro E F c d μ hE hF hm hc hcd hμ hgap
  have hw := hz.one_lt_w
  obtain ⟨S, hs, h⟩ := Sampling.detection hw.le
    (E := E) (fun i hi => (hE i hi).2.1) hc hcd hF hm hε hμ hgap
  refine ⟨S, hs, le_trans ?_ h⟩
  have hw₀ := zero_lt_one.trans hw
  have hΛ : 0 ≤ Sampling.reciprocalSum F := by unfold Sampling.reciprocalSum; positivity
  have hle := (reciprocalSum_le hF).trans (hdZ E hE)
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + Sampling.reciprocalSum F / ε)
    (add_le_add_right (div_le_div_of_nonneg_right hle hε.le) 1) 2
  have hbound := add_le_add (mul_le_mul_of_nonneg_left (hcZ E hE)
      (by positivity : 0 ≤ w z ^ (-1 / 8 : ℝ)))
    (mul_le_mul_of_nonneg_left hp (by positivity :
      0 ≤ 4 * (2 ^ (K+1) * w z ^ (-1 / 4 : ℝ))))
  linarith only [hbound, hsmall]

theorem exceptional_marked (a : ℝ) (K : ℕ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ f : ℕ → ℕ, ∀ v : Node,
      Entry f z (lengthAt a z) K v →
      Exceptional K a z ε f v → Mark K a z ε f v := by
  filter_upwards [eventual_mark K hε, eventually_LargeAt K, eventually_shift_le a]
    with z hmark hz hshift
  intro f v hv h
  obtain ⟨m, hm, hgap⟩ := h
  have hprod := (hv.included.safe hz).prod_pos
  have hμ : 0 < sieveMass a z v :=
    div_pos (mul_pos (Nat.cast_pos.mpr hshift.1) (V₀_pos z)) (Nat.cast_pos.mpr hprod)
  refine ⟨m, hm, hmark (hv.band hz) ?_ ?_ ?_ ?_ hμ ?_⟩
  · intro T hT
    obtain ⟨ps, u, hu, _, rfl⟩ := mem_family.mp hT
    exact fun p hp => hu.available p (List.mem_toFinset.mp hp)
  · intro T hT
    exact (family_card hT).trans_le hm
  · exact fun _ _ => Nat.cast_nonneg _
  · intro T _
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hv.included.points_sub_large))
  · unfold rowCount Sampling.reciprocalSum
    rw [family_count, family_harmonic f z m v hprod]
    exact hgap

/-- At this point the only exceptional mass needing control is that of entries
marked by one of the two sample tests, with the pins fixed before sampling. -/
def MarkedControl : Prop :=
  ∀ a : ℝ, 2 ≤ a → ∀ᶠ K : ℕ in atTop, ∀ ε τ : ℝ, 0 < ε → 0 < τ →
    ∀ᶠ z : ℝ in atTop, ∀ f : ℕ → ℕ, ∃ e : Node → Bool,
      Profitable K a z f e ∧
      reciprocalMass ((entries K a z f e).filter (Mark K a z ε f)) ≤ τ / B z ^ 2

theorem boundary_of_marked (h : MarkedControl) : BoundaryControl := by
  intro a ha
  filter_upwards [h a ha] with K hK
  intro ε τ hε hτ
  filter_upwards [hK ε τ hε hτ, exceptional_marked a K hε, eventually_LargeAt K]
    with z hz hmark hl
  intro f
  obtain ⟨e, he, hb⟩ := hz f
  refine ⟨e, he, le_trans ?_ hb⟩
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro u hu
  obtain ⟨hi, hfail⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hi, hmark f u (is_entry hl hi) hfail⟩

theorem cuts_of_marks (hs : Interior.InputSieve) (ht : Interior.InputTail)
    (h : MarkedControl) {c : ℝ} (hc : 0 < c) : CutEstimates c :=
  cutEstimates_of_boundary hs ht (boundary_of_marked h) hc

end PrimeCover.SieveTree
