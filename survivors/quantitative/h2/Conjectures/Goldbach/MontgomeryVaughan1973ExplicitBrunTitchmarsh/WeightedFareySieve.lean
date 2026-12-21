-- Edited for Lean 4.34.1. Adjusted Mathlib imports.
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.WeightedLargeSieve

/- Adapted from the analytic number theory library of lixiang90 at project revision 0851ae8f, AnalyticNumberTheory.SieveMethods.WeightedFareySieve, Apache License 2.0. -/
open Finset Real

open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.SieveMethods

 

noncomputable def fareySieveCost (N Q q : ℕ) : ℝ :=
  (N:ℝ)+(weightedHilbertConstant/π)*(q:ℝ)*(Q:ℝ)

 

theorem weighted_farey_large_sieve (a : ℕ→ℂ) (M N Q : ℕ) (hQ : 1≤ Q) :
    (∑q∈Icc 1 Q,∑r∈(range q).filter (fun r => Nat.Coprime r q),
        ‖trigPoly a M N ((r:ℝ)/q)‖^2/fareySieveCost N Q q)≤
      ∑n∈Ioc M (M+N),‖a n‖^2 := by
  let J := fareyPairs Q
  let α (p : ↥J) := fareyFraction p.val
  let δ (p : ↥J) := ((p.val.1:ℝ)*(Q:ℝ))⁻¹
  have hb (p : ↥J) := mem_Icc.mp (farey_denominator_mem p.prop)
  have hden (p : ↥J) : 1≤(p.val.1:ℝ) := by exact_mod_cast (hb p).1
  have hQ' : (1:ℝ)≤ Q := by exact_mod_cast hQ
  have hd p : 0<δ p := inv_pos.mpr (mul_pos (zero_lt_one.trans_le (hden p)) (zero_lt_one.trans_le hQ'))
  have h₁ p : δ p≤1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (hden p) hQ')
  have hsep (p q : ↥J) (hpq : p≠q) : δ p≤ distToInt (α p-α q) := by
    apply le_trans _ (farey_pair_spacing p.prop q.prop (fun h => hpq (Subtype.ext h)))
    apply inv_anti₀ (mul_pos (zero_lt_one.trans_le (hden p)) (zero_lt_one.trans_le (hden q)))
    gcongr; exact_mod_cast (hb q).2
  have H := weighted_analytic_large_sieve α δ hd h₁ hsep a M N
  have he (p : ↥J) : (N:ℝ)+weightedHilbertConstant/(π*δ p)=fareySieveCost N Q p.val.1 := by
    unfold fareySieveCost δ; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
  simp_rw [he] at H
  change (∑p : ↥(fareyPairs Q),‖trigPoly a M N (fareyFraction p.val)‖^2/fareySieveCost N Q p.val.1)≤_ at H
  rw [Finset.sum_coe_sort (fareyPairs Q) (fun p => ‖trigPoly a M N (fareyFraction p)‖^2/fareySieveCost N Q p.1)] at H
  apply le_trans (le_of_eq _) H
  dsimp [fareyPairs,fareyFraction]
  rw [sum_biUnion]
  · refine sum_congr rfl fun q _ => ?_
    rw [sum_image]; intro r₁ _ r₂ _ h; exact (Prod.mk.inj h).2
  · intro q₁ _ q₂ _ hne
    rw [Function.onFun,Finset.disjoint_left]
    rintro ⟨q,r⟩ h₁ h₂
    obtain ⟨_,_,ha⟩ := mem_image.mp h₁
    obtain ⟨_,_,hb⟩ := mem_image.mp h₂
    exact hne (Prod.mk.inj (ha.trans hb.symm)).1

 

theorem weighted_arithmetic_large_sieve (Ω : ℕ→Finset ℕ) (a : ℕ→ℂ) (M N Q : ℕ) (hQ : 1≤ Q)
    (hΩ : ∀p,p.Prime → p≤ Q → Ω p⊆range p ∧ (Ω p).card<p)
    (ha : ∀p,p.Prime → p≤ Q → ∀n∈Ioc M (M+N),n % p∈Ω p → a n=0) :
    (∑q∈(Icc 1 Q).filter Squarefree,sieveWeight Ω q/fareySieveCost N Q q)*
      ‖∑n∈Ioc M (M+N),a n‖^2≤∑n∈Ioc M (M+N),‖a n‖^2 := by
  have hC (q : ℕ) : 0≤ fareySieveCost N Q q := by unfold fareySieveCost; positivity [weightedHilbertConstant_pos]
  rw [sum_mul]
  apply le_trans _ (weighted_farey_large_sieve a M N Q hQ)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset Squarefree (Icc 1 Q))
    (fun q _ _ => sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (hC q)))
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hqI,hsq⟩ := mem_filter.mp hq
  obtain ⟨hq₁,hqQ⟩ := mem_Icc.mp hqI
  have hpQ p (hp : p∈q.primeFactors) : p≤ Q := (Nat.le_of_dvd hq₁ (Nat.mem_primeFactors.mp hp).2.1).trans hqQ
  have H := arithmetic_large_sieve_squarefree Ω a M N q hq₁ hsq
    (fun p hp => hΩ p (Nat.mem_primeFactors.mp hp).1 (hpQ p hp))
    (fun p hp => ha p (Nat.mem_primeFactors.mp hp).1 (hpQ p hp))
  rw [div_mul_eq_mul_div,←sum_div]
  exact div_le_div_of_nonneg_right H (hC q)

end AnalyticNumberTheory.SieveMethods
