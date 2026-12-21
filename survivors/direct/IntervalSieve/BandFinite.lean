module

public import IntervalSieve.Targets
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite comparisons for the sum over the primes removed at the upper end. -/

noncomputable section
open Filter Finset
namespace PrimeCover.IntervalSieve.BandAux

theorem primes_eq (n : ℕ) :
    primesUpTo n = (Ioc 0 n).filter Nat.Prime := by
  ext p
  simp only [primesUpTo, mem_filter, mem_Icc, mem_Ioc]
  exact ⟨fun h => ⟨⟨h.2.pos, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1.2⟩, h.2⟩⟩

theorem cutoff_bounds {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ z : ℝ in atTop, 1 ≤ 2 * fringe k z ∧ 2 * fringe k z ≤ z := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (s := 1) zero_lt_one).bound
    zero_lt_one
  filter_upwards [hsmall, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
      eventually_gt_atTop (1 : ℝ)] with z h hl hz
  have hz0 := zero_lt_one.trans hz
  have hl0 := Real.log_pos hz
  have hpos : 0 < (Real.log z)^k := by positivity
  change ‖Real.log z ^ (k : ℝ)‖ ≤ 1 * ‖z ^ (1 : ℝ)‖ at h
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hpos, abs_of_pos hz0, one_mul] at h
  have h2 : 2 ≤ (Real.log z)^k :=
    hl.trans (by simpa using pow_le_pow_right₀ (show 1 ≤ Real.log z by linarith) hk)
  rw [fringe, ← mul_div_assoc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  exact ⟨by linarith, by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left h2 hz0.le⟩

private theorem primes_mono {m n : ℕ} (h : m ≤ n) : primesUpTo m ⊆ primesUpTo n := by
  intro p hp
  obtain ⟨hh, hpr⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hh).1, (mem_Icc.mp hh).2.trans h⟩, hpr⟩

theorem sum_band_eq {k : ℕ} {z : ℝ}
    (hpos : 0 ≤ 2 * fringe k z) (hle : 2 * fringe k z ≤ z) :
    (∑ p ∈ band k z, Real.log p / (p : ℝ)) =
      (∑ p ∈ primesUpTo ⌊z⌋₊, Real.log p / (p : ℝ)) -
      (∑ p ∈ primesUpTo ⌊2 * fringe k z⌋₊, Real.log p / (p : ℝ)) := by
  have hd : band k z = primesUpTo ⌊z⌋₊ \ primesUpTo ⌊2 * fringe k z⌋₊ := by
    ext p
    rw [band, mem_filter, Finset.mem_sdiff]
    refine and_congr_right fun hp => ?_
    have hpr := (mem_filter.mp hp).2
    simp only [primesUpTo, mem_filter, mem_Icc, hpr.two_le, hpr,
      Nat.le_floor_iff hpos, true_and, and_true, not_le]
  rw [hd, sum_sdiff_eq_sub (primes_mono (Nat.floor_mono hle))]

/-- On subtracting the two Mertens estimates the main term is
k log log z − log 2. The bounded errors at both endpoints are absorbed
by half of k log log z, uniformly in the coefficient k ≥ 1. -/
theorem weighted_band_lower {C : ℝ}
    (hbound : ∀ x : ℝ, 1 ≤ x → |(∑ p ∈ primesUpTo ⌊x⌋₊, Real.log p / (p : ℝ)) -
      Real.log x| ≤ C) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ z : ℝ in atTop, (k : ℝ) * Real.log (Real.log z) / 2 ≤
      ∑ p ∈ band k z, Real.log p / (p : ℝ) := by
  have hll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [cutoff_bounds hk, eventually_gt_atTop (1 : ℝ),
    hll.eventually (eventually_ge_atTop 0),
    hll.eventually (eventually_ge_atTop (2 * (Real.log 2 + 2 * C)))] with z h hz hl ht
  change 0 ≤ Real.log (Real.log z) at hl
  change 2 * (Real.log 2 + 2 * C) ≤ Real.log (Real.log z) at ht
  have hz0 := zero_lt_one.trans hz
  have hl0 := Real.log_pos hz
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hklog := le_mul_of_one_le_left hl hk'
  have hu := (abs_le.mp (hbound z hz.le)).1
  have hd := (abs_le.mp (hbound (2 * fringe k z) h.1)).2
  have he : Real.log (2 * fringe k z) =
      Real.log 2 + (Real.log z - (k : ℝ) * Real.log (Real.log z)) := by
    rw [fringe, Real.log_mul (by positivity) (by positivity), Real.log_div hz0.ne'
      (by positivity), Real.log_pow]
  rw [he] at hd
  rw [sum_band_eq (zero_le_one.trans h.1) h.2]
  linarith only [ht, hklog, hu, hd]

/-- The small primes and the primes strictly between the two cutoffs form
a disjoint subset of the primes up to z. All missing factors lie in [0,1]. -/
private theorem euler_comparison {z : ℝ} {p : ℕ} (hw : w z ≤ z) (hp : p ≤ ⌊z⌋₊) :
    (∏ t ∈ primesUpTo ⌊z⌋₊, (1 - 1 / (t : ℝ))) ≤
      V₀ z * ∏ t ∈ (primesUpTo p).filter (fun t => ⌊w z⌋₊ < t ∧ t < p),
        (1 - 1 / (t : ℝ)) := by
  let S := primesUpTo ⌊w z⌋₊
  let T := (primesUpTo p).filter (fun t => ⌊w z⌋₊ < t ∧ t < p)
  have hST : Disjoint S T := by
    refine disjoint_left.mpr fun t hS hT => ?_
    exact (mem_filter.mp hT).2.1.not_ge (mem_Icc.mp (mem_filter.mp hS).1).2
  have hsub : S ∪ T ⊆ primesUpTo ⌊z⌋₊ :=
    union_subset (primes_mono (Nat.floor_mono hw)) ((filter_subset _ _).trans (primes_mono hp))
  rw [V₀, ← prod_union hST]
  refine prod_le_prod_of_subset_of_le_one₀ hsub ?_ ?_
  · intro t ht
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (mem_filter.mp ht).2.one_le
    exact sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one ht1).trans (by simp))
  · intro t _ _
    exact sub_le_self _ (by positivity)

/-- Remove a log weight from each summand using p ≤ z. -/
theorem trim_comparison {k : ℕ} {z c : ℝ} (hz : 1 < z) (hw : w z ≤ z)
    (hc : 0 < c)
    (he : c / Real.log z ≤ ∏ p ∈ primesUpTo ⌊z⌋₊, (1 - 1 / (p : ℝ)))
    (hs : (k : ℝ) * Real.log (Real.log z) / 2 ≤ ∑ p ∈ band k z, Real.log p / (p : ℝ)) :
    c / 2 * (k : ℝ) * core z ≤ trimWeight k z := by
  have hl := Real.log_pos hz
  calc
    _ = (c / Real.log z) * ((k : ℝ) * Real.log (Real.log z) / 2) / Real.log z := by
      unfold core
      field_simp
    _ ≤ (c / Real.log z) * (∑ p ∈ band k z, Real.log p / (p : ℝ)) / Real.log z :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hl.le
    _ ≤ _ := by
      rw [div_le_iff₀ hl, trimWeight, mul_sum, mul_sum, sum_mul]
      refine sum_le_sum fun p hp => ?_
      have hp' := mem_filter.mp (mem_filter.mp hp).1
      have hpz := (mem_Icc.mp hp'.1).2
      have hple : (p : ℝ) ≤ z := (Nat.le_floor_iff (zero_le_one.trans hz.le)).mp hpz
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
      have he' := he.trans (euler_comparison hw hpz)
      calc
        _ ≤ c / Real.log z * (Real.log z / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (Real.log_le_log hp0 hple) hp0.le) (by positivity)
        _ ≤ _ := (mul_le_mul_of_nonneg_right he'
          (show 0 ≤ Real.log z / (p : ℝ) by positivity)).trans_eq (by ring)

end PrimeCover.IntervalSieve.BandAux
