module

public import PrimeCover.Statement

@[expose] public section

/-! # Uniform survivor counts after decreasing the prime cutoff -/

noncomputable section
open Filter Finset
namespace PrimeCover.IntervalSieve

def fringe (k : ℕ) (z : ℝ) : ℝ := z / (Real.log z) ^ k

def band (k : ℕ) (z : ℝ) : Finset ℕ :=
  (primesUpTo ⌊z⌋₊).filter fun p => 2 * fringe k z < (p : ℝ)

def trimWeight (k : ℕ) (z : ℝ) : ℝ :=
  V₀ z * ∑ p ∈ band k z,
    (∏ t ∈ (primesUpTo p).filter (fun t => ⌊w z⌋₊ < t ∧ t < p),
      (1 - 1 / (t : ℝ))) / (p : ℝ)

def core (z : ℝ) : ℝ := Real.log (Real.log z) / (Real.log z)^2

def BandMass : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ᶠ z : ℝ in atTop,
    c * (k : ℝ) * core z ≤ trimWeight k z

def PrunedBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ a : ℝ, 2 ≤ a → ∀ᶠ z : ℝ in atTop, ∀ f : ℕ → ℕ,
    (lengthAt a z : ℝ) * trimWeight k z ≤
      ((survivors ⌊fringe k z⌋₊ (lengthAt a z) f).card : ℝ)

/-- A lower bound with arbitrarily large coefficient, uniform in the residue classes. -/
def StrongSurvival : Prop :=
  ∀ b : ℕ, ∀ C : ℝ, 0 < C → ∀ᶠ y : ℕ in atTop, ∀ f : ℕ → ℕ,
    C * (y : ℝ) * core y ≤
      ((survivors ⌊Real.sqrt y * (Real.log y)^b⌋₊ y f).card : ℝ)

end PrimeCover.IntervalSieve
