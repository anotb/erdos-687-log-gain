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
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Polynomial.Basic

open Polynomial
open scoped Polynomial.Bivariate

namespace Jacobsthal.Grid

theorem resultant_nonzero {first second : ℝ[X][Y]} (irreducible : Irreducible first)
    (positive : 0 < first.natDegree) (separate : ¬ first ∣ second) :
    Polynomial.resultant first second ≠ 0 := by
  let embedding := algebraMap ℝ[X] (FractionRing ℝ[X])
  have injective : Function.Injective embedding :=
    IsFractionRing.injective ℝ[X] (FractionRing ℝ[X])
  have prim := irreducible.isPrimitive positive.ne'
  have mapped : Irreducible (first.map embedding) :=
    (prim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing ℝ[X])).mp irreducible
  have apart : ¬ first.map embedding ∣ second.map embedding := by
    intro divides
    exact separate ((prim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing ℝ[X])).mpr divides)
  have coprime : IsCoprime (first.map embedding) (second.map embedding) :=
    mapped.coprime_iff_not_dvd.mpr apart
  intro zero
  apply Polynomial.resultant_ne_zero _ _ coprime
  rw [natDegree_map_eq_of_injective injective first, natDegree_map_eq_of_injective injective second,
    resultant_map_map, zero, embedding.map_zero]

end Jacobsthal.Grid
