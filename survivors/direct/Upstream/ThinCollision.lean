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

public import Upstream.ThinPolynomial

@[expose] public section

noncomputable section
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean Filter
open ErdosSourceCollision ErdosLineCollision ErdosRichLine ErdosPrimitiveIntercept ErdosInverseAlignment
open ErdosInversePrimeBin ErdosInverseBoxHeight ErdosSourcePolynomial ErdosSourceLineBudget ErdosConvexGraph
open ErdosAuxiliaryPolynomial ErdosInverseStructured
open scoped Classical
namespace PrimeCover.Inverse

set_option maxHeartbeats 800000 in
theorem thin_bad (eta alpha : ℝ)
    (heta : 0 < eta) (halpha : 0 < alpha) :
    ∀ᶠ z : ℝ in atTop, 1 < z ∧ ∀ R xi S c : ℝ, 0 < c → z^(alpha/2) ≤ c*R →
      z^alpha ≤ R → R ≤ z^((1 : ℝ)/100) → eta ≤ xi → xi ≤ 1 →
      ∀ (a : ℕ → ℤ) (T : ℕ → Finset ℤ) (l : PrimitiveIntegerLine) (r : InterceptReduction l)
        (X : Finset (ℤ × ℤ)), (∀ v ∈ X,l.Contains v) → (∀ v ∈ X,InSquare S v) →
        Set.InjOn Prod.fst (X : Set (ℤ × ℤ)) → S ≤ z^3 → z^((93 : ℝ)/100) ≤ (X.card : ℝ) →
        (∑ p ∈ primeBin R xi,((T p).card : ℝ)) ≤ ((primeBin R xi).card : ℝ)*(c^2*R)/(Real.log z)^6 →
        (l.denominator : ℝ) ≤ R*(sourceZ z)^10 →
        (∑ p ∈ unalignedPrimes (primeBin R xi) a r,((incidentPoints X (a p) p (T p)).card : ℝ))+
          (∑ p ∈ ignoredPrimes (primeBin R xi) l.denominator,((incidentPoints X (a p) p (T p)).card : ℝ)) ≤
            (c/2)*((primeBin R xi).card : ℝ)*(X.card : ℝ) := by
  classical
  obtain ⟨R0,hR0⟩ := eventually_atTop.mp (uniform_prime_bin_count heta)
  have hs := uniform_collision_error (3/alpha) eta (1/4) (by positivity) heta (by norm_num)
  filter_upwards [sourceZ_le_small_power,
    eventual_value_budget_small (alpha/2) (alpha*eta/4) (by positivity) (by positivity),
    hs,(tendsto_rpow_atTop halpha).eventually_ge_atTop R0] with z hzZ hsmall hz hzR
  refine ⟨hz.1,?_⟩
  intro R xi S c hc hcr hRlo hRhi hxi hxi1 a T l r X hline hbox hinj hS hN hthin hden
  have hb := hR0 R (hzR.trans hRlo)
  have hR : 1 < R := by linarith [hb.1]
  have hRpos : 0 < R := by linarith
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hxipos : 0 ≤ xi := heta.le.trans hxi
  let P := primeBin R xi
  let U := unalignedPrimes P a r
  have hsub : U ⊆ P := Finset.filter_subset _ _
  have hprime (p : ℕ) (hp : p ∈ P) : Nat.Prime p := ((mem_primeBin hRpos.le hxipos p).mp hp).1
  have hplarge (p : ℕ) (hp : p ∈ P) : z^alpha ≤ (p : ℝ) :=
    hRlo.trans (((mem_primeBin hRpos.le hxipos p).mp hp).2.1.le)
  have hcount : eta*R/(4*Real.log R) ≤ (P.card : ℝ) := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxi hRpos.le)
      (by positivity : 0 ≤ 4*Real.log R)).trans
    exact (hb.2 xi hxi hxi1).1
  have hcollision := actual_collision_bound r U X a T hline
    (fun p hp => hprime p (hsub hp))
    (fun _ hp => (Finset.mem_filter.mp hp).2.1)
    (fun _ hp => (Finset.mem_filter.mp hp).2.2)
    hinj S z alpha hbox hz.1 halpha (fun p hp => hplarge p (hsub hp)) hS
  have hKU : (∑ p ∈ U,((T p).card : ℝ)) ≤ ∑ p ∈ P,((T p).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
  have hI : (∑ p ∈ U,((incidentPoints X (a p) p (T p)).card : ℝ)) ≤ (P.card : ℝ)*(X.card : ℝ) :=
    (total_incidence_le_product U X a T).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _))
  let N := (X.card : ℝ)
  let n := (P.card : ℝ)
  let I := ∑ p ∈ U,((incidentPoints X (a p) p (T p)).card : ℝ)
  have hz0 : 0 < z := by linarith [hz.1]
  have hn : 0 < n := (div_pos (mul_pos heta hRpos) (mul_pos (by norm_num) hlogR)).trans_le hcount
  have hNp : 0 < N := (Real.rpow_pos_of_pos hz0 _).trans_le hN
  have hL : 0 < Real.log z := by linarith [hz.2.1]
  have hsq : (I/(n*N))^2 ≤ (c/4)^2 := by
    apply (normalized_collision_bound I _ (3/alpha) n (c^2*R) N (Real.log z)
      (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)
      hn hNp hL hcollision (hKU.trans hthin) hI).trans
    calc
      _ = c^2*((3/alpha)*R/(n*(Real.log z)^6)+R/(N*(Real.log z)^6)) := by ring
      _ ≤ c^2*((1:ℝ)/4)^2 := mul_le_mul_of_nonneg_left
        (hz.2.2 R N n hR hRhi hN hcount) (sq_nonneg _)
      _ = _ := by ring
  have hratio : I/(n*N) ≤ c/4 := le_of_sq_le_sq hsq (by positivity)
  have hU : I ≤ (c/4)*n*N := by
    rw [mul_assoc]
    exact (div_le_iff₀ (mul_pos hn hNp)).mp hratio
  have hheight := source_denominator_le_z hzZ.1 hRpos.le hzZ.2.1.le hRhi hzZ.2.2 hden
  have hcard := ignoredPrimes_card_le P l.denominator l.denominator_pos hprime z alpha
    hz.1 halpha hplarge hheight
  have hRz : R ≤ z := by
    apply hRhi.trans
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hz.1.le
      (by norm_num : (1 : ℝ)/100 ≤ 1)
  have hsmall' : 1/alpha ≤ (c/4)*n := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ c/4))
    have hlog : 16*Real.log R ≤ alpha*eta*(c*R) := by
      linarith [Real.log_le_log hRpos hRz, hsmall.2.2 _ hcr, Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num),
        show 0 ≤ 8*(c*R)/(Real.log z)^4 by positivity,
        show 0 ≤ 3*(c*R)/Real.log z by positivity]
    field_simp
    linarith
  have hIg : (∑ p ∈ ignoredPrimes P l.denominator,
      ((incidentPoints X (a p) p (T p)).card : ℝ)) ≤ (c/4)*n*N :=
    (total_incidence_le_product _ _ _ _).trans (mul_le_mul_of_nonneg_right
      (hcard.trans hsmall') hNp.le)
  exact (add_le_add hU hIg).trans (show c/4*n*N+c/4*n*N ≤ c/2*n*N by linarith)

end PrimeCover.Inverse
