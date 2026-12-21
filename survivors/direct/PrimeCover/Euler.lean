module

public import PrimeCover.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A lower bound for the small-prime Euler factor by an integer product. -/
noncomputable section
open Filter Finset
namespace PrimeCover

theorem integer_product (n : ℕ) (hn : 1 ≤ n) :
    (∏ i ∈ Icc 2 n, (1 - 1 / (i : ℝ))) = 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega), ih, Nat.cast_add, Nat.cast_one]
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    field_simp
    ring

theorem euler_lower {z : ℝ} (hw : 1 ≤ w z) :
    1 / w z ≤ V₀ z := by
  have hn : 1 ≤ ⌊w z⌋₊ := Nat.le_floor (by simpa using hw)
  have hp : (0 : ℝ) < ⌊w z⌋₊ := by exact_mod_cast (show 0 < ⌊w z⌋₊ by omega)
  have hle : 1 / w z ≤ 1 / (⌊w z⌋₊ : ℝ) :=
    one_div_le_one_div_of_le hp (Nat.floor_le (by linarith))
  rw [← integer_product _ hn] at hle
  refine hle.trans (Finset.prod_le_prod_of_subset_of_le_one₀
    (s := primesUpTo ⌊w z⌋₊) (filter_subset _ _) ?_ ?_)
  · intro i hi
    have hi' : (1 : ℝ) ≤ i := by
      exact_mod_cast (show 1 ≤ i from le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hi).1)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hi' |>.trans (by simp))
  · intro i _ _
    exact sub_le_self _ (by positivity)

/-- Only the elementary lower bound 1/log^3 is needed to delete the remaining primes. -/
theorem factor_lower (hw : Tendsto w atTop atTop) :
    ∀ᶠ z : ℝ in atTop, ∀ t : ℝ, 0 ≤ t →
      t / (Real.log z)^3 ≤ t * V₀ z / (B z)^2 := by
  filter_upwards [hw.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hw).eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with z hwz h1 h2 hz
  simp only [Function.comp_apply] at h1 h2
  have hz' : 0 < Real.log z := by linarith
  have hwle : w z ≤ Real.log z :=
    div_le_self hz'.le (one_le_pow₀ h2)
  have hvl : 1 / Real.log z ≤ V₀ z :=
    (one_div_le_one_div_of_le (by linarith : 0 < w z) hwle).trans (euler_lower hwz)
  have hbl : B z ≤ Real.log z := div_le_self hz'.le h1
  have hbp : 0 < B z := div_pos hz' (by linarith)
  intro t ht
  calc
    t / (Real.log z)^3 = t * (1 / Real.log z) / (Real.log z)^2 := by
      field_simp
    _ ≤ t * (1 / Real.log z) / (B z)^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hbp.le hbl 2)
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvl ht) (sq_nonneg _)

end PrimeCover
