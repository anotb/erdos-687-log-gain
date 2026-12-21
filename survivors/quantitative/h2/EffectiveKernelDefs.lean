-- Edited for Lean 4.34.1. Narrowed Mathlib imports for the Windows build.
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
namespace Jacobsthal.Effective

def sqKernel (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ioc 0 ⌊1 / t⌋₊, (1 - (j : ℝ) * t) ^ 2

def kernelError (t : ℝ) : ℝ := sqKernel t - 1 / (3 * t)

end Jacobsthal.Effective
