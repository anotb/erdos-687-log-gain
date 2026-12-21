module

public import IntervalSieve.Selection
public import IntervalSieve.Assembly
public import IntervalSieve.Band
public import IntervalSieve.Rescale
public import IntervalSieve.Extremal
public import Upstream.Margin

@[expose] public section

/-! # A uniform improvement at the square-root cutoff

Only the signed gain in the two-length tree must be restricted by the
first prime bin. Each of the three losses retains its original budget.
The cutoff can be multiplied by any fixed power of the logarithm.
-/

open Filter
namespace PrimeCover.IntervalSieve

theorem pruned_bound : PrunedBound :=
  assemble (fun k hk => estimates k hk coefficient_pos) reference_margin

theorem strong_survival : StrongSurvival :=
  strong_of_pruned band_mass pruned_bound

/-- The same uniform estimate without any of the auxiliary definitions. -/
theorem many_survivors :
    ∀ b : ℕ, ∀ C : ℝ, 0 < C → ∀ᶠ y : ℕ in atTop, ∀ f : ℕ → ℕ,
      C * (y : ℝ) * (Real.log (Real.log y) / (Real.log y)^2) ≤
        (((Finset.Icc 1 y).filter fun n =>
          ∀ p ∈ (Finset.Icc 2 ⌊Real.sqrt y * (Real.log y)^b⌋₊).filter Nat.Prime,
            ¬ n ≡ f p [MOD p]).card : ℝ) :=
  strong_survival

end PrimeCover.IntervalSieve

namespace BanksFordTao

/-- Banks, Ford and Tao, §1.7(1), for their quantity in (1.11). -/
theorem tendsto_W :
    Tendsto (fun y : ℝ => (W y : ℝ) * (Real.log y)^2 / (y * Real.log (Real.log y)))
      atTop atTop :=
  tendsto_W_of_strong PrimeCover.IntervalSieve.strong_survival

end BanksFordTao
