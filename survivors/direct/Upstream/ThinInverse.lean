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

public import Upstream.ThinCollision

@[expose] public section

noncomputable section
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean Filter
open ErdosSourceCollision ErdosLineCollision ErdosRichLine ErdosPrimitiveIntercept ErdosInverseAlignment
open ErdosInversePrimeBin ErdosInverseBoxHeight ErdosSourcePolynomial ErdosSourceLineBudget ErdosConvexGraph
open ErdosAuxiliaryPolynomial ErdosInverseStructured
open scoped Classical
namespace PrimeCover.Inverse

set_option maxHeartbeats 800000 in
theorem no_rich (C Cparent eta alpha : ℝ)
    (hC : 0 ≤ C) (hCp : 0 ≤ Cparent) (heta : 0 < eta) (halpha : 0 < alpha) :
    ∀ᶠ z : ℝ in atTop, 2 ≤ z ∧ ∀ S R p q xi c : ℝ, 0 < c → c ≤ 1 → z^(alpha/2) ≤ c*R →
      1 ≤ p → 0 < q → p*q ≤ (sourceY z : ℝ) →
      1 ≤ S/q → S/q ≤ (1+1:ℝ)^(C*Real.log (sourceB z)) →
      z^alpha ≤ R → R ≤ z^((1 : ℝ)/100) → eta ≤ xi → xi ≤ 1 → p ≤ 2*R →
      Real.logb (sourceW z) ((sourceY z : ℝ)/(p*q)) ≤ Cparent →
      ∀ (a : ℕ → ℤ) (T : ℕ → Finset ℤ),
        (∑ p ∈ primeBin R xi,((T p).card : ℝ)) ≤ ((primeBin R xi).card : ℝ)*(c^2*R)/(Real.log z)^6 →
        ∀ X : Finset (ℤ × ℤ), (∀ v ∈ X,InSquare S v) →
          Set.InjOn Prod.fst (X : Set (ℤ × ℤ)) → S/(sourceZ z)^4 ≤ (X.card : ℝ) →
          (∀ v ∈ X,∀ ell ∈ v.1.toNat.primeFactors,(v.2 : ZMod ell) = (a ell : ZMod ell)) →
          (∀ v ∈ X,c*((primeBin R xi).card : ℝ) ≤
            ((nonstructuredPrimes (primeBin R xi) a T S R (sourceZ z) (c/4) v).card : ℝ)) → False := by
  classical
  obtain ⟨R0,hR0⟩ := eventually_atTop.mp (uniform_prime_bin_many heta 1)
  filter_upwards [thin_polynomial eta alpha heta halpha, thin_bad eta alpha heta halpha,
    uniform_extraction_budget Cparent hCp,uniform_source_square_scale C hC,source_Z_ge_two,
    (tendsto_rpow_atTop halpha).eventually_ge_atTop R0]
    with z hRich hBad hBudget hScale hZ2 hzR
  refine ⟨hRich.1,?_⟩
  intro S R p q xi c hc hc1 hcr hp hq hpq hratio hinfl hRlo hRhi hxi hxi1 hpR hlen a T hthin
    X hbox hinj hsize hclass hrich
  have hcounts := hR0 R (hzR.trans hRlo)
  have hR1 : 1 ≤ R := by linarith [hcounts.1]
  have hRpos : 0 < R := by linarith
  have hPpos : 0 < (primeBin R xi).card := by
    have hh := hcounts.2 xi hxi hxi1
    omega
  have hqS : q ≤ S := (one_le_div hq).mp hratio
  have hS0 : 0 ≤ S := hq.le.trans hqS
  have hZpos : 0 < sourceZ z := by linarith
  have hbudget := hBudget.2 p q R S (by linarith) hq hpR hRhi hqS hlen
  have hthin' : (∑ r : primeBin R xi,((T r.val).card : ℝ)) ≤
      ((primeBin R xi).card : ℝ)*(c^2*R)/(Real.log z)^6 := by
    calc
      _ = ∑ p ∈ primeBin R xi,((T p).card : ℝ) :=
        Finset.sum_coe_sort (primeBin R xi) (fun p : ℕ => ((T p).card : ℝ))
      _ ≤ _ := hthin
  have hpolyRich : ∀ v ∈ X,RichPoint R xi c (fun r => T r.val) (fun r => a r.val) v :=
    fun v hv => nonstructured_richness_implies_polynomial_richness R xi c S (sourceZ z) (c/4) a T v (hrich v hv)
  have hSupper := hScale.2.2 S R p q 1 hp hq hpq hratio hinfl hR1 hRhi zero_le_one le_rfl
  obtain ⟨Q,hQ,hD,hvand⟩ := hRich.2.2 R xi S c hc hc1 hcr hRlo hRhi hxi hxi1 hSupper
    (fun r => T r.val) (fun r => a r.val) hthin'
  have hzero : ∀ v∈X, MvPolynomial.eval ![v.1,v.2] Q = 0 := by
    intro v hv
    obtain ⟨I,hIP,hI,hinc⟩ := hpolyRich v hv
    exact hvand v.1 v.2 (hbox v hv).1 (hbox v hv).2 I hIP hI hinc
  obtain ⟨l,Y,hsub,hlarge,hline,hdN,haN,hbN⟩ :=
    integer_polynomial_rich_line Q hQ (sourceDegree z R) hD S hS0 X hbox hzero hinj
      (S/(R*(sourceZ z)^6)) hbudget.2.1 (hbudget.2.2.trans_le hsize)
  have hYposR : (0 : ℝ) < Y.card := by linarith [hbudget.2.1]
  have hYpos : 0 < Y.card := by exact_mod_cast hYposR
  have hYbox : ∀ v ∈ Y,InSquare S v := fun v hv => hbox v (hsub hv)
  have hYinj : Set.InjOn Prod.fst (Y : Set (ℤ × ℤ)) := fun _ hv _ hw he => hinj (hsub hv) (hsub hw) he
  have hYclass : ∀ v ∈ Y,∀ ell ∈ v.1.toNat.primeFactors,(v.2 : ZMod ell) = (a ell : ZMod ell) :=
    fun v hv => hclass v (hsub hv)
  have hYrich : ∀ v ∈ Y,c*((primeBin R xi).card : ℝ) ≤
      ((nonstructuredPrimes (primeBin R xi) a T S R (sourceZ z) (c/4) v).card : ℝ) :=
    fun v hv => hrich v (hsub hv)
  have hYsize : z^((93 : ℝ)/100) ≤ (Y.card : ℝ) := hbudget.1.trans hlarge.le
  obtain ⟨hd6,ha6,hb6⟩ := source_line_heights l S R (sourceZ z) (Y.card : ℝ) hS0 hRpos hZpos hYposR hlarge hdN haN hbN
  obtain ⟨hd10,_ha10,hb10⟩ := source_line_height_slack l S R (sourceZ z) hS0 hRpos.le hZ2 hd6 ha6 hb6
  obtain ⟨r⟩ := exists_intercept_reduction l
  have hbad := hBad.2 R xi S c hc hcr hRlo hRhi hxi hxi1 a T l r Y hline hYbox hYinj hSupper hYsize hthin hd10
  exact no_rich_nonstructured_line r (primeBin R xi) Y a T S R (sourceZ z) c hc hPpos hYpos hS0 hRpos.le
    hline hYbox hYclass hd10 hb10 hYrich hbad

end PrimeCover.Inverse
