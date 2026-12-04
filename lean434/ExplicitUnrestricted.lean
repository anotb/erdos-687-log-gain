import HighRetentionCore
import SharpProgression
import FixedTransfer

namespace LogGain.Verified
open Filter Asymptotics

/-- The unrestricted covering bound for Erdős problem 687. -/
theorem one_thirty_second :
    (fun x : ℕ => (Y x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ)^2 / (Real.log (x : ℝ))^(2 + (1/32 : ℝ))) := by
  rw [show (1/32 : ℝ) = 2 * (1/64 : ℝ) by norm_num]
  exact FixedTransfer.fixed_power (κ := 1/64) (ε := 1/10000) (c := 339/10000)
    (P := 214/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Source.sharp_core_pointwise ProgressionBridge.sharp_progression_214

#print axioms one_thirty_second
end LogGain.Verified
