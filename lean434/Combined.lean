import LogGain
import PrimeMass

/-! The reciprocal-prime estimate is discharged internally. The two remaining
hypotheses are the quantitative core and the individual progression bound. -/
namespace LogGain
open Filter Asymptotics

theorem dyadic_prime_mass : PrimeMassEstimate := DyadicPrimeMass.prime_mass

theorem improved_of_core_and_progression
    (base : CoreEstimate) (prog : ProgressionEstimate) :
    ∃ δ : ℝ, 0 < δ ∧ (fun x : ℕ => (Y x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ)^2 / (Real.log (x : ℝ))^(2+δ)) :=
  fixed_log_gain_of_estimates base prog dyadic_prime_mass

#print axioms improved_of_core_and_progression
end LogGain
