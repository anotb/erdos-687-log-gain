module

public import IntervalSieve.BandFinite
import PrimeNumberTheoremAnd.Erdos970.MertensClassical

@[expose] public section

/-!
# Lower bound for the weight of the removed primes

The first Mertens estimate supplies a log-weighted sum over the band.
The third supplies a lower bound for the product over all primes up to z.
Both inputs come from the pinned PrimeNumberTheoremAnd dependency.
-/

noncomputable section
open Filter Finset
namespace PrimeCover.IntervalSieve

private theorem euler_product_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℝ in atTop,
      c / Real.log z ≤ ∏ p ∈ primesUpTo ⌊z⌋₊, (1 - 1 / (p : ℝ)) := by
  refine ⟨Real.exp (-Real.eulerMascheroniConstant) * Real.exp (-1), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Erdos970.Mertens.E₃.bound'.bound zero_lt_one] with z hz he
  change ‖Erdos970.Mertens.E₃ z‖ ≤ 1 * ‖(1 : ℝ)‖ at he
  rw [Real.norm_eq_abs, norm_one, one_mul] at he
  rw [BandAux.primes_eq, Erdos970.Mertens.prod_one_minus_div_prime_eq hz]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp he).1)
      (Real.exp_pos _).le) (Real.log_pos hz).le

/-- The coefficient is independent of k. The lower threshold on z may depend on k. -/
theorem band_mass : BandMass := by
  obtain ⟨c, hc, he⟩ := euler_product_lower
  refine ⟨c / 2, by positivity, ?_⟩
  intro k hk
  have hsum := BandAux.weighted_band_lower (C := Real.log 4 + 4)
    (fun x hx => by
      rw [BandAux.primes_eq]
      exact Erdos970.Mertens.sum_log_prime_div_eq_log hx) hk
  filter_upwards [eventually_gt_atTop (1 : ℝ), he, hsum,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop 1)] with z hz hez hsz hll
  change 1 ≤ Real.log (Real.log z) at hll
  have hw : w z ≤ z :=
    (div_le_self (Real.log_pos hz).le (one_le_pow₀ hll)).trans
      ((Real.log_le_sub_one_of_pos (zero_lt_one.trans hz)).trans (sub_le_self _ zero_le_one))
  exact BandAux.trim_comparison hz hw hc hez hsz

end PrimeCover.IntervalSieve
