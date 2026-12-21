/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusBoxBound
public import Upstream.FrozenRectangle
public import Upstream.ThinInverse

@[expose] public section

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosCofactorChoices ErdosInverseCells ErdosInverseBoxHeight ErdosInversePrimeBin
open LogarithmicBinScale LogarithmicBinPartition
open ErdosInverseAlignment ErdosInverseStructured
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Boxes LargeModulus

variable {K : ℕ} {a z ξ α C : ℝ} {f : ℕ → ℕ} {U : Box}

/-- Geometric and arithmetic data of a full bin box. No condition concerns
the mark, the choice of the random sample, or the resulting list. -/
structure Geometry (W : Window K a z ξ α f U) (C : ℝ) : Prop where
  bin : ∃ t : ℝ, ξ/4 ≤ t ∧ t ≤ ξ ∧ W.P = primeBin W.R t
  upper : W.R ≤ z ^ ((1:ℝ)/100)
  length : ∀ p ∈ W.P, ∀ q ∈ W.Q, p*q ≤ sourceY z ∧
    Real.logb (w z) ((sourceY z : ℝ) / ((p : ℝ)*q)) ≤ (K:ℝ)+2
  range : ∀ q ∈ W.Q, 1 ≤ W.V/(q:ℝ) ∧
    W.V/(q:ℝ) ≤ (1+ξ)^(C*Real.log (B z))
  data : ∃ m : Fin (binCount (w z) z ξ) → ℕ, W.Q = cofactorChoices (actualBins z ξ) m ∧
    W.V = cofactorScale z ξ m ∧ ((∑ i, m i : ℕ) : ℝ) ≤ C*Real.log (B z) ∧
    ∀ q ∈ W.Q, ∀ r ∈ W.Q, grid f z ξ K m q = grid f z ξ K m r →
      W.lo q = W.lo r ∧ W.hi q = W.hi r

end PrimeCover.SieveTree.Frozen.Source
