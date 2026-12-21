import IntervalRate.Minimum
import IntervalRate.Main
import IntervalRate.Arbitrary

/-!
# A quantitative lower bound for the interval sieve

The interval counts, their uniformity in the residue classes and the
extremum over the real cutoff are specified without any analytic hypothesis.
-/

open Filter Finset
open scoped Classical
noncomputable section

namespace BanksFordTao

theorem W_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop,
      c * y * (Real.log (Real.log y))^2 / (Real.log y)^2 ≤ (W y : ℝ) :=
  of_integer_bound IntervalRate.root_bound

theorem tendsto_W :
    Tendsto (fun y : ℝ => (W y : ℝ) * Real.log y ^ 2 / (y * Real.log (Real.log y)))
      atTop atTop :=
  tendsto_of_rate W_lower

theorem survivor_count :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ a : ℕ → ℕ,
      δ * (m : ℝ) * (Real.log (Real.log m))^2 / (Real.log m)^2 ≤
        (((range m).filter fun n =>
          ∀ p : ℕ, p.Prime →
            (p : ℝ) < Real.sqrt m * Real.exp (δ * (Real.log (Real.log m))^2) →
            n % p ≠ a p % p).card : ℝ) :=
  IntervalRate.beyond_root_bound

end BanksFordTao

namespace IntervalRate

/-- A quantitative form of the covering bound. Only the cardinality of the
set of primes is restricted. The cutoff is uniform in all residue classes. -/
theorem arbitrary_primes :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      (k : ℝ)^2 * Real.exp (-c * Real.log (Real.log k)^2) ≤ (m : ℝ) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k → ∀ r : ℕ → ℕ,
      c * (m : ℝ) * Real.log (Real.log m)^2 / Real.log m^2 ≤
        (((range m).filter fun n => ∀ p ∈ P, n % p ≠ r p % p).card : ℝ) :=
  length_form (arbitrary_of_beyond beyond_root_bound)

end IntervalRate
