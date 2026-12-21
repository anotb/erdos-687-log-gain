-- Edited for Lean 4.34.1. Adjusted Mathlib imports.
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.LiminfLimsup
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.Abel

/- Adapted from the analytic number theory library of lixiang90 at project revision 0851ae8f, AnalyticNumberTheory.PrimeDistribution.ArithmeticProgressions, Apache License 2.0. -/
namespace AnalyticNumberTheory.PrimeDistribution

open Finset MeasureTheory Set Filter Asymptotics

open Complex (I reProdIm)

open scoped Topology ArithmeticFunction.vonMangoldt

open AnalyticNumberTheory.AnalyticTools.Summation

open Classical

 

 

noncomputable def primeCountingAP (x : ℝ) (q a : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card

 

noncomputable def piAP (x : ℝ) (q a : ℕ) : ℝ :=
  (primeCountingAP x q a : ℝ)

 

end AnalyticNumberTheory.PrimeDistribution
