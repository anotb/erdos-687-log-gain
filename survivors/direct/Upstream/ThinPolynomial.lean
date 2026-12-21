/-
Copyright 2026 OpenAI and Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0

Adapts OpenAI, OAI/NumberTheory/Jacobsthal, revision
fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb, Harmonic.OriginalSourcePolynomial,
Estimates.NonstructuredCounts, Analysis.NormalizedCollisionSmallness,
Estimates.ActualUnalignedIncidence and Estimates.SourceRichSetContradiction.
The density c may vary with the cutoff and the bin in all the theorems below.
-/
module

public import OAI.NumberTheory.Jacobsthal.Estimates.SourceRichSetContradiction

@[expose] public section

/-! # The inverse incidence bound with variable density

Set the interpolation degree using cR in place of R and charge c² times
the old slope budget. This is enough even when the target density is a
negative fixed power of w. The prime bin itself remains at R. All
eventual thresholds in this module are independent of c.
-/
noncomputable section
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean Filter
open ErdosSourceCollision ErdosLineCollision ErdosRichLine ErdosPrimitiveIntercept ErdosInverseAlignment
open ErdosInversePrimeBin ErdosInverseBoxHeight ErdosSourcePolynomial ErdosSourceLineBudget ErdosConvexGraph
open ErdosAuxiliaryPolynomial ErdosInverseStructured
open scoped Classical
namespace PrimeCover.Inverse

theorem thin_polynomial (eta alpha : ℝ)
    (heta : 0 < eta) (halpha : 0 < alpha) :
    ∀ᶠ z : ℝ in atTop, 2 ≤ z ∧ 1 ≤ Real.log z ∧ ∀ R xi S c : ℝ, 0 < c → c ≤ 1 → z^(alpha/2) ≤ c*R →
      z^alpha ≤ R → R ≤ z^((1 : ℝ)/100) → eta ≤ xi → xi ≤ 1 → S ≤ z^3 →
      ∀ (T : primeBin R xi → Finset ℤ) (a : primeBin R xi → ℤ),
        (∑ p : primeBin R xi, ((T p).card : ℝ)) ≤ ((primeBin R xi).card : ℝ)*(c^2*R)/(Real.log z)^6 →
        ∃ Q : MvPolynomial (Fin 2) ℤ, Q ≠ 0 ∧ Q.totalDegree ≤ sourceDegree z R ∧
          ∀ (x y : ℤ), (0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ S) →
          (0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ S) → ∀ (I : Finset ℕ) (hIP : I ⊆ primeBin R xi),
          c*((primeBin R xi).card : ℝ) ≤ (I.card : ℝ) →
          (∀ p : I, IntegerLineIncidence (primeBin R xi) T a x y ⟨p.val,hIP p.property⟩) →
          MvPolynomial.eval ![x,y] Q = 0 := by
  obtain ⟨R0,hR0⟩ := Filter.eventually_atTop.mp (uniform_prime_bin_budgets heta)
  obtain ⟨R₁,hR₁⟩ := Filter.eventually_atTop.mp (uniform_prime_bin_count heta)
  have hbig := (tendsto_rpow_atTop halpha).eventually_ge_atTop R0
  filter_upwards [eventual_value_budget_small (alpha/2) (eta/4) (by positivity) (by positivity),
    hbig,(tendsto_rpow_atTop halpha).eventually_ge_atTop R₁]
    with z hsmall hbig hlarge
  refine ⟨hsmall.1,hsmall.2.1,?_⟩
  intro R xi S c hc hc1 hcr hRlo hRhi hxi hxi1 hS T a hthin
  have hbin := hR0 R (hbig.trans hRlo)
  have hR : 0 < R := by linarith [hbin.1]
  have hL : 0 < Real.log z := by linarith [hsmall.2.1]
  have hxi0 : 0 ≤ xi := heta.le.trans hxi
  have hRz : R ≤ z := by
    apply hRhi.trans
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by linarith [hsmall.1] : 1 ≤ z) (by norm_num : (1 : ℝ)/100 ≤ 1)
  have hprime : ∀ p ∈ primeBin R xi, Nat.Prime p := fun p hp =>
    ((mem_primeBin hR.le hxi0 p).mp hp).1
  obtain ⟨Q,H,hQ,hD,hH,hcoeff,hline,hheight,hlift⟩ :=
    exists_integer_auxiliary_polynomial_lifting (primeBin R xi) hprime T a (sourceDegree z (c*R))
  have hbudgets := hbin.2 xi hxi hxi1
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith [hbin.1])
  have hcard : ((primeBin R xi).card : ℝ) ≤ 2*R / Real.log R := by
    refine ((hR₁ R (hlarge.trans hRlo)).2 xi hxi hxi1).2.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hR.le) hlogR.le
  have hcost : (∑ p : primeBin R xi, ((T p).card : ℝ)*Real.log (p.val : ℝ)) ≤
      4*(c*R)^2/(Real.log z)^6 := by
    calc
      _ ≤ ∑ p : primeBin R xi, ((T p).card : ℝ)*(2*Real.log R) :=
        Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left
          (prime_bin_log_upper hbin.1 hxi0 hxi1 p) (Nat.cast_nonneg _))
      _ ≤ ((2*R/Real.log R)*(c^2*R)/(Real.log z)^6)*(2*Real.log R) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hthin.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity))) (by positivity)
      _ = _ := by field_simp; ring
  have hcost0 : 0 ≤ ∑ p : primeBin R xi, ((T p).card : ℝ)*Real.log (p.val : ℝ) := by
    apply Finset.sum_nonneg
    intro p hp
    apply mul_nonneg (Nat.cast_nonneg _)
    apply Real.log_nonneg
    exact_mod_cast Nat.succ_le_of_lt (hprime p p.property).pos
  have hheight' := source_coefficient_log_bound (mul_pos hc hR) hL hcost0 hcost hheight
  have hcR : c*R ≤ R := mul_le_of_le_one_left hR.le hc1
  have hvalue := source_value_log_budget hsmall.1 (mul_pos hc hR) (hcR.trans hRz) hsmall.2.1 hH hS hheight'
  have hstrict : logarithmicValueBudget (sourceDegree z (c*R)) H S < c*eta*R/4 := by
    have h := hvalue.trans_lt (hsmall.2.2 _ hcr)
    convert! h using 1
    ring
  have hmono : sourceDegree z (c*R) ≤ sourceDegree z R :=
    Nat.floor_mono (div_le_div_of_nonneg_right hcR (sq_nonneg _))
  refine ⟨Q, hQ, hD.trans hmono, ?_⟩
  intro x y hx hy I hIP hrich hinc
  exact hlift S x y hx hy I hIP hinc (hstrict.trans_le (hbudgets.2 c hc.le I hIP hrich))

end PrimeCover.Inverse
