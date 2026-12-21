/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.FrozenMarks
public import Upstream.InteriorOpenAI
public import JacobsthalLogGain.ReferenceEighth

@[expose] public section

/-! # The explicit reference margin and the remaining boundary estimate

The factor four is reserved in the P006 assembly inequality. The limit is
OpenAI's, and its strict numerical lower bound comes from ReferenceEighth.
We use both at the same reference length, independently of the counting exponent.
-/
noncomputable section
open Filter OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosInverseBoxHeight ErdosCorrectionLimit LogarithmicBinPartition
open ErdosSourceReferenceMargin ReferenceSourceDecomposition

namespace PrimeCover
open SieveTree

def coefficient : ℝ := Real.exp Real.eulerMascheroniConstant * 313 / 10000

theorem coefficient_pos : 0 < coefficient := by
  unfold coefficient
  positivity

theorem reference_margin : ReferenceMargin coefficient := by
  have hb := mul_lt_mul_of_pos_left LogGain.EighthReference.reference_margin_eighth
    (Real.exp_pos Real.eulerMascheroniConstant)
  have he := actual_sourceReference_tendsto.eventually (Ioi_mem_nhds hb)
  apply History.margin_of_O_bound
  filter_upwards [he, actual_root_eventually (1/100), eventually_gt_atTop (1:ℝ)]
    with top hh hroot ht1
  change Real.exp Real.eulerMascheroniConstant * (1252 / 10000) <
    (sourceB top)^2 * sourceReference (sourceW top) (sourceRootNode (1/100) top) at hh
  rw [SourceRootReference.source_reference_root_polynomial (1/100) top ht1 hroot.2.1] at hh
  exact (le_of_eq (by unfold coefficient; ring)).trans hh.le

theorem cost_above_cut (a : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ z : ℝ in atTop, ∀ (f : ℕ → ℕ) (stop : Node → Bool) (n : ℕ),
      (∀ u, Included f z (lengthAt a z) u → residual z u ≤ K → stop u = true) →
      cutSum f (admission z) stop (fun u => |raw u - sieveMass a z u|) 0 n
        (root f ⌊w z⌋₊ ⌊z⌋₊ (lengthAt a z)) ≤
        coefficient * (lengthAt a z : ℝ) * V₀ z / B z ^ 2 :=
  Interior.interior_cost Interior.input_sieve Interior.input_tail a _ coefficient_pos

theorem mass_at_cut :
    ∀ᶠ K : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in atTop,
      ∀ (f : ℕ → ℕ) (N : ℕ) (F : Finset Node),
      (∀ u ∈ F, Included f z N u ∧ (K : ℝ) / 3 < residual z u ∧ residual z u ≤ K) →
      (∑ u ∈ F, 1 / (u.path.prod : ℝ)) ≤ C / B z ^ 2 :=
  Interior.entry_mass Interior.input_tail

theorem cuts_of_boundary (h : BoundaryControl) : CutEstimates coefficient :=
  cutEstimates_of_boundary Interior.input_sieve Interior.input_tail h coefficient_pos

theorem main_of_boundary (h : BoundaryControl) : Main :=
  main_of_estimates coefficient_pos reference_margin (cuts_of_boundary h)

theorem main_of_marks (h : MarkedControl) : Main :=
  main_of_boundary (boundary_of_marked h)

theorem main_of_frozen (h : Frozen.Control) : Main :=
  main_of_boundary (Frozen.boundary_of_frozen h)

end PrimeCover
