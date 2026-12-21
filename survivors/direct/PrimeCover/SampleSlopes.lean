/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusBox

@[expose] public section

/-! # A common thin slope family after one refinement -/
noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus.Window
open SieveTree SieveTree.Frozen SieveTree.Boxes

/-- For a fixed frozen window and a fixed test, select marked pairs
simultaneously. The slope sets depend only on the resulting refinement
and on the prime. The common modulus is chosen after the mark set. -/
def SampleSlopes {K : ℕ} {a z ξ α : ℝ} {f : ℕ → ℕ} {U : Box}
    (W : Window K a z ξ α f U) (F : ℕ) (ε : ℝ) : Prop :=
  ∀ (j : TestIndex K) (S : Finset ℕ) (A : Finset (ℕ × ℕ)),
    A.Nonempty →
    (∀ x ∈ A, x.1 ∈ W.P ∧ x.2 ∈ W.Q ∧ W.marked ε j S x.1 x.2) →
    (∀ x ∈ A, ∀ y ∈ A, (W.node j x.2).available = (W.node j y.2).available ∧
      W.familyAt j x.2 = W.familyAt j y.2 ∧ W.spanAt j x.2 = W.spanAt j y.2) →
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ scale z ∧ ∃ B ⊆ A, A.card ≤ 4 * B.card ∧
      ∀ q ∈ W.Q, ∃ T : ℕ → Finset ℤ,
        (∀ p ∈ W.P, ((T p).card : ℝ) ≤ W.R / w z ^ F) ∧
        ∀ x ∈ B, x.2 ≡ q [MOD M] → rep f x.2 ≡ rep f q [MOD M] →
          ∃ s ∈ T x.1, ((rep f x.2) : ZMod x.1) = f x.1 - (s : ZMod x.1) * x.2

end PrimeCover.LargeModulus.Window
