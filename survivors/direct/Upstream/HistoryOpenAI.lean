/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.HistoryBridge
public import OAI.NumberTheory.Jacobsthal.Estimates.SourceRootReference

@[expose] public section

/-! # OpenAI's reference bound on the actual P006 polynomial

The upstream polynomial uses FinitePathGeometry.Side and sorted lists. The
identifications below include arbitrary side and gap, not just the root.
The final theorem uses the positive existential margin of the source.
-/
noncomputable section
open Filter OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosInverseBoxHeight ErdosCorrectionLimit LogarithmicBinPartition
namespace PrimeCover.SieveTree.History

theorem admitted_iff_O (t : ℝ) (i : Bool) (r : ℝ) (ps : List ℕ) :
    admitted t i r ps ↔
      ReferenceAdmission.admitted t (if i then .even else .odd) r ps := by
  induction ps generalizing i r with
  | nil => simp [admitted, ReferenceAdmission.admitted]
  | cons p ps ih =>
    rw [admitted, ReferenceAdmission.admitted, ih]
    cases i <;>
      simp [childAdmitted, ReferenceAdmission.childAdmitted,
        FinitePathGeometry.Side.flip, ErdosPrimeInputs.HarmonicPrimeMeasure.primeExponent]

theorem prefixes_eq_O (t : ℝ) (P : Finset ℕ) (i : Bool) (r : ℝ) :
    referencePrefixes t P i r =
      ReferenceAdmission.referencePrefixes t P (if i then .even else .odd) r := by
  classical
  ext ps
  simp only [referencePrefixes, ReferenceAdmission.referencePrefixes, Finset.mem_filter,
    admitted_iff_O]
  rfl

theorem polynomial_eq_O (t : ℝ) (P : Finset ℕ) (i : Bool) (r : ℝ) :
    referencePolynomial t P i r =
      ReferenceAdmission.referencePolynomial t P (if i then .even else .odd) r := by
  rw [referencePolynomial, prefixes_eq_O]
  rfl

theorem root_polynomial_eq_O (f : ℕ → ℕ) (N : ℕ) {z : ℝ} (hn : 0 < lengthAt 2 z) :
    polynomial f (admission z) (root f ⌊w z⌋₊ ⌊z⌋₊ N) =
      ReferenceAdmission.referencePolynomial (sourceW z) (sourcePrimeSet (sourceW z) z)
        (sourceRootNode (1/100) z).side (sourceRootNode (1/100) z).gap := by
  rw [root_polynomial_eq f N hn, polynomial_eq_O]
  rfl

theorem margin_of_O_bound (c : ℝ)
    (h : ∀ᶠ z : ℝ in atTop, 4 * c ≤ (sourceB z)^2 *
      ReferenceAdmission.referencePolynomial (sourceW z) (sourcePrimeSet (sourceW z) z)
        (sourceRootNode (1/100) z).side (sourceRootNode (1/100) z).gap) :
    ReferenceMargin c := by
  apply margin_of_bound c
  filter_upwards [h] with z hz
  rw [polynomial_eq_O]
  exact hz

theorem exists_margin : ∃ c : ℝ, 0 < c ∧ ReferenceMargin c := by
  obtain ⟨cL, hcL, h⟩ := SourceRootReference.source_root_polynomial_margin
  refine ⟨cL / 4, div_pos hcL (by norm_num), margin_of_O_bound _ ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  exact h

end PrimeCover.SieveTree.History
