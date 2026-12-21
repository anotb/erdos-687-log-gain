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
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.WeightedPeriodicHilbert
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.LargeSieve

/- Adapted from the analytic number theory library of lixiang90 at project revision 0851ae8f, AnalyticNumberTheory.SieveMethods.WeightedLargeSieve, Apache License 2.0. -/
open Finset Real Complex

open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.SieveMethods

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

 

theorem weighted_hilbert_cosecant (α δ : ι→ℝ) (hδ : ∀i,0<δ i) (hδ₁ : ∀i,δ i≤1)
    (hsep : ∀i j,i≠j → δ i≤ distToInt (α i-α j)) (u : ι→ℂ) :
    ‖∑i,∑j,star (u i)*u j/((Real.sin (π*(α i-α j)):ℝ):ℂ)‖≤
      (weightedHilbertConstant/π)*∑i,‖u i‖^2/δ i :=
  weighted_periodic_hilbert (@weighted_hilbert_inequality) α δ hδ hδ₁ hsep u

 

theorem weighted_analytic_large_sieve (α δ : ι→ℝ) (hδ : ∀i,0<δ i) (hδ₁ : ∀i,δ i≤1)
    (hsep : ∀i j,i≠j → δ i≤ distToInt (α i-α j)) (a : ℕ→ℂ) (M N : ℕ) :
    (∑r,‖trigPoly a M N (α r)‖^2/((N:ℝ)+weightedHilbertConstant/(π*δ r)))≤
      ∑n∈Ioc M (M+N),‖a n‖^2 := by
  let W := fun r => (N:ℝ)+weightedHilbertConstant/(π*δ r)
  let w := fun r => Real.sqrt (W r)
  have hW r : 0<W r := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (div_pos weightedHilbertConstant_pos (mul_pos pi_pos (hδ r)))
  have hw r : 0<w r := sqrt_pos.mpr (hW r)
  have hw2 r : w r^2=W r := Real.sq_sqrt (hW r).le
  let S := Ioc M (M+N)
  let c (r : ι) (n : ℕ) := e (α r*(n:ℝ))/(w r:ℂ)
  have hs r (_ : r∈(univ : Finset ι)) s (_ : s∈(univ : Finset ι)) (hrs : r≠s) :
      Real.sin (π*(α r-α s))≠0 := by
    intro he
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp he
    have hki : α r-α s=(k:ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hh := (hsep r s hrs).trans (distToInt_le_abs_sub (α r-α s) k)
    rw [hki,sub_self,abs_zero] at hh;exact (hδ r).not_ge hh
  have hp (u : ι→ℂ) : ‖∑r,∑s,if r=s then 0 else
      u r*star (u s)/((Real.sin (π*(α r-α s)):ℝ):ℂ)‖≤
      ∑r,(weightedHilbertConstant/(π*δ r))*‖u r‖^2 := by
    have hh := weighted_hilbert_cosecant α δ hδ hδ₁ hsep (fun r => star (u r))
    simp only [star_star,norm_star,mul_sum] at hh
    convert hh using 1
    · congr 1;refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      by_cases h : r=s <;> simp [h]
    · refine sum_congr rfl fun r _ => ?_;ring
  have hdual (b : ι→ℂ) : (∑n∈S,‖∑r,b r*c r n‖^2)≤1*(∑r,‖b r‖^2) := by
    let v := fun r => b r/(w r:ℂ)
    have H := (abs_le.mp (dual_large_sieve_of_cosecant univ α (fun r => weightedHilbertConstant/(π*δ r))
      hs hp v M N)).2
    have hb (n : ℕ) : (∑r,b r*c r n)=∑r,v r*e (α r*(n:ℝ)) := by
      refine sum_congr rfl fun r _ => ?_; dsimp [c,v];ring
    simp_rw [hb];rw [one_mul]
    calc
      _ ≤ (N:ℝ)*(∑r,‖v r‖^2)+∑r,(weightedHilbertConstant/(π*δ r))*‖v r‖^2 := by
        dsimp [S]; linarith only [H]
      _ = _ := by
        rw [mul_sum,←sum_add_distrib];refine sum_congr rfl fun r _ => ?_
        rw [←add_mul];change W r*‖b r/(w r:ℂ)‖^2=_
        rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (hw r).le,div_pow,hw2]
        field_simp [(hW r).ne']
  have H := ((duality_iff S univ c (by norm_num : (0:ℝ)≤1)).mpr hdual) a
  rw [one_mul] at H
  convert H using 1
  refine sum_congr rfl fun r _ => ?_
  have he : (∑n∈S,a n*c r n)=trigPoly a M N (α r)/(w r:ℂ) := by
    unfold trigPoly;rw [sum_div];refine sum_congr rfl fun n _ => ?_;dsimp [c]; ring
  rw [he,norm_div,div_pow,Complex.norm_real,Real.norm_of_nonneg (hw r).le,hw2]

end AnalyticNumberTheory.SieveMethods
