/-
Copyright 2026 OpenAI and Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0

This file separates two elementary steps in the adaptation of the
canonical-group argument to a first-bin cutoff.
-/
module

public import IntervalSieve.Pruned
public import OAI.NumberTheory.Jacobsthal.Partitions.CrossingBandGeometry

@[expose] public section

noncomputable section
namespace PrimeCover.IntervalSieve
open Finset
open scoped Classical

/-- A family formed by replacing a single prime within its bin has a
constant first bin, including when the varying prime is the first one. -/
theorem first_bin {ι : Type*} (label : ℕ → ι) (pre tail : List ℕ)
    {p : ℕ} {bin : ι} (h : label p = bin) :
    label ((pre ++ p :: tail).headD 0) = (pre.map label).headD bin := by
  cases pre with
  | nil => exact h
  | cons => rfl

/-- A constant Boolean choice preserves the sign of a group total,
without requiring the individual terms to be nonnegative. -/
theorem masked_sign {α : Type*} {G : Finset α} {F : α → ℝ} (choose : α → Bool)
    (fixed : Bool) (hsame : ∀ i ∈ G, choose i = fixed) (hsign : 0 ≤ ∑ i ∈ G, F i) :
    0 ≤ ∑ i ∈ G, if choose i then F i else 0 := by
  cases fixed with
  | false =>
    refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_).symm
    simp only [hsame i hi, Bool.false_eq_true, ↓reduceIte]
  | true =>
    refine hsign.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    simp only [hsame i hi, ↓reduceIte]

/-- A bin may straddle the fringe. The factor-two separation leaves
room to retain such a bin in full. -/
theorem separates_of_bins (k : ℕ) {z : ℝ} (hw : 0 < w z) (ht : w z < z)
    (left : ℕ → ℝ)
    (bounds : ∀ p : ℕ, w z < (p : ℝ) → (p : ℝ) ≤ z →
      left p ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * left p) :
    Separates k z (fun p => decide (left p ≤ fringe k z)) := by
  intro p _hp hlo hhi
  have hpw : w z < (p : ℝ) := by
    by_contra! h
    exact (not_le_of_gt hlo) ((Nat.le_floor_iff hw.le).mpr h)
  have hpz : (p : ℝ) ≤ z := (Nat.le_floor_iff (hw.trans ht).le).mp hhi
  obtain ⟨hl, hu⟩ := bounds p hpw hpz
  constructor
  · intro h
    exact decide_eq_true (hl.trans h)
  · intro h
    apply decide_eq_false_iff_not.mpr
    intro hkeep
    exact (not_le_of_gt h) (hu.trans (mul_le_mul_of_nonneg_left hkeep (by norm_num)))

open OAI.Erdos970.NumberTheoryLean
open LogarithmicBinScale LogarithmicBinEndpoints LogarithmicBinLabels

/-- Every prime up to the fringe is retained. The relative bin width
is at most one, so no prime beyond twice the fringe can be retained. -/
theorem separates_bins (k : ℕ) {z ξ : ℝ} (hw : 1 < w z) (ht : w z < z)
    (hx : 0 < ξ) (hx' : ξ ≤ 1) :
    Separates k z (fun p => decide
      (LogarithmicBinEndpoints.lower (w z) z ξ (label (zero_lt_one.trans hw) ht hx p) ≤ fringe k z)) := by
  have hw0 := zero_lt_one.trans hw
  refine separates_of_bins k hw0 ht (fun p => LogarithmicBinEndpoints.lower (w z) z ξ (label hw0 ht hx p)) ?_
  intro p hpw hpz
  let i := label hw0 ht hx p
  have hb := label_value_bounds hw0 ht hx ⟨hpw, hpz⟩
  have hwidth : width (w z) z ξ i ≤ 1 := (effectiveWidth_le hw0 ht hx).trans hx'
  have hr : 0 ≤ LogarithmicBinEndpoints.lower (w z) z ξ i := (endpoint_pos hw0 i.1).le
  refine ⟨hb.1.le, hb.2.trans ?_⟩
  change (1 + width (w z) z ξ i) * LogarithmicBinEndpoints.lower (w z) z ξ i ≤ 2 * LogarithmicBinEndpoints.lower (w z) z ξ i
  exact mul_le_mul_of_nonneg_right (by linarith only [hwidth]) hr

end PrimeCover.IntervalSieve
