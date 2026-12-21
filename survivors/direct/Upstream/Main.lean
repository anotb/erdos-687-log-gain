/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.InverseLists
public import Upstream.SmallArithmetic
public import PrimeCover.Paper

@[expose] public section

/-! # All fixed logarithmic powers

The constant in the survivor theorem is independent of the exponent.
The threshold is chosen after fixing that exponent, before the residue
assignment. No quantitative dependence of the threshold on the exponent
is claimed.
-/
noncomputable section
open Filter Asymptotics
namespace PrimeCover
open SieveTree.Frozen.Source

/-- A positive tolerance for each of the three costs can be chosen freely. -/
theorem cuts_for_any_tolerance {c : ℝ} (hc : 0 < c) : CutEstimates c :=
  cuts_of_small small_arithmetic hc

/-- Use the same tolerance as in the reference polynomial estimate. -/
theorem cut_estimates : CutEstimates coefficient :=
  cuts_for_any_tolerance coefficient_pos

/-- Quantitative form of Theorem 1.2, with an explicit absolute constant. -/
theorem survivors_bound (a : ℝ) (ha : 2 ≤ a) :
    ∀ᶠ z : ℝ in atTop, ∀ f : ℕ → ℕ,
      (Real.exp Real.eulerMascheroniConstant * 313 / 10000) *
        (lengthAt a z : ℝ) * V₀ z / (B z) ^ 2 ≤
        ((survivors ⌊z⌋₊ (lengthAt a z) f).card : ℝ) :=
  explicit_of_estimates reference_margin cut_estimates a ha

/-- All five components of the reviewed specification. -/
theorem main_proof : Main :=
  main_of_survival ⟨coefficient, coefficient_pos, survivors_bound⟩

/-- Theorem 1.1 in the real-cutoff and individual-supremum conventions. -/
theorem paper_proof (a : ℝ) (ha : 0 < a) :
    ((fun x : ℝ => (Y ⌊x⌋₊ : ℝ)) =O[atTop] (scale a)) ∧
    ((fun k : ℕ => ((sSup (values k) : ℕ) : ℝ)) =O[atTop] (fun k : ℕ => scale a k)) :=
  paper_of_survival main_proof.1 a ha

end PrimeCover
