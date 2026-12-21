module

public import IntervalSieve.Targets
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Rescaling the pruned sieve

Put t = √y and d = k + b + 1. With z = t (log t)^d the interval at exponent
2d eventually has length between y/2 and y, even after rounding. The spare
logarithm in d makes the reduced prime cutoff at least t (log y)^b. Thus the
factor k from the band mass gives any fixed coefficient at the original length.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace PrimeCover.IntervalSieve

private def shift (d : ℕ) (t : ℝ) : ℝ := t * Real.log t ^ d

private theorem shift_ge (d : ℕ) {t : ℝ} (ht : 0 < t) (hl : 1 ≤ Real.log t) :
    t ≤ shift d t :=
  le_mul_of_one_le_right ht.le (one_le_pow₀ hl)

private theorem tendsto_shift (d : ℕ) : Tendsto (shift d) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with t ht hl
  exact shift_ge d ht hl

private theorem log_ratio (d : ℕ) :
    Tendsto (fun t : ℝ => Real.log (shift d t) / Real.log t) atTop (𝓝 1) := by
  have hzero : Tendsto (fun t : ℝ => Real.log (Real.log t) / Real.log t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hzero.const_mul (d : ℝ))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  rw [shift, Real.log_mul ht₀.ne' (by positivity), Real.log_pow]
  field_simp

private theorem length_bounds (d : ℕ) :
    ∀ᶠ t : ℝ in atTop,
      t^2 ≤ 2 * (lengthAt (↑(d * 2 : ℕ)) (shift d t) : ℝ) ∧
      (lengthAt (↑(d * 2 : ℕ)) (shift d t) : ℝ) ≤ t^2 := by
  have hpow : Tendsto (fun t : ℝ => (Real.log (shift d t) / Real.log t)^(d * 2))
      atTop (𝓝 1) := by simpa using (log_ratio d).pow (d * 2)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    hpow.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 4/3))] with t ht hl hr
  have ht₀ : 0 < t := by linarith
  have hl₀ : 0 < Real.log t := zero_lt_one.trans_le hl
  have hz := Real.log_le_log ht₀ (shift_ge d ht₀ hl)
  have hz₀ := hl₀.trans_le hz
  have hfrac : (3 : ℝ) / 4 ≤ (Real.log t)^(d * 2) / (Real.log (shift d t))^(d * 2) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_pow, div_lt_iff₀ (by positivity)] at hr
    linarith only [hr]
  have he : scale (↑(d * 2 : ℕ)) (shift d t) =
      t^2 * ((Real.log t)^(d * 2) / (Real.log (shift d t))^(d * 2)) := by
    rw [scale, Real.rpow_natCast, ← mul_div_assoc]
    simp only [shift, mul_pow, ← pow_mul]
  have hlo : t^2 * (3/4) ≤ scale (↑(d * 2 : ℕ)) (shift d t) := by
    rw [he]
    exact mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
  have hup : scale (↑(d * 2 : ℕ)) (shift d t) ≤ t^2 := by
    rw [he]
    exact mul_le_of_le_one_right (sq_nonneg _) (div_le_one_of_le₀
      (pow_le_pow_left₀ hl₀.le hz _) (by positivity))
  unfold lengthAt
  constructor
  · have hf := Nat.lt_floor_add_one (scale (↑(d * 2 : ℕ)) (shift d t))
    linarith only [hf, hlo, pow_le_pow_left₀ (by norm_num) ht 2]
  · exact (Nat.floor_le ((by positivity : 0 ≤ t^2 * (3 / 4)).trans hlo)).trans hup

private theorem core_bound {t z : ℝ}
    (ht : 2 ≤ Real.log t) (hl : Real.log t ≤ Real.log z)
    (hu : Real.log z ≤ 2 * Real.log t) :
    0 ≤ core z ∧ core (t^2) ≤ 2 * core z := by
  have ht₀ : 0 < Real.log t := by linarith
  have hz₀ := ht₀.trans_le hl
  have hll := Real.log_nonneg (show 1 ≤ Real.log z by linarith)
  have hy : 2 * Real.log t ≤ (Real.log z)^2 := by
    rw [sq]
    exact mul_le_mul (ht.trans hl) hl ht₀.le hz₀.le
  have hy' := Real.log_le_log (by positivity) hy
  rw [Real.log_pow, Nat.cast_ofNat] at hy'
  unfold core
  refine ⟨div_nonneg hll (sq_nonneg _), ?_⟩
  rw [Real.log_pow, Nat.cast_ofNat, ← mul_div_assoc]
  exact (div_le_div_of_nonneg_right hy' (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hz₀.le hu 2))

private theorem fringe_bound (k b : ℕ) {t : ℝ} (ht : 0 < t)
    (hl : 0 < Real.log (shift (k + b + 1) t))
    (hu : Real.log (shift (k + b + 1) t) ≤ 2 * Real.log t)
    (hlarge : 2^(k + b) ≤ Real.log t) :
    t * (Real.log (t^2))^b ≤ fringe k (shift (k + b + 1) t) := by
  have ht₀ : 0 < Real.log t := (by positivity : (0 : ℝ) < 2^(k + b)).trans_le hlarge
  rw [fringe, Real.log_pow, Nat.cast_ofNat, le_div_iff₀ (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  calc
    _ ≤ (2 * Real.log t)^b * (2 * Real.log t)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hu k) (by positivity)
    _ = 2^(k + b) * (Real.log t)^(k + b) := by rw [← pow_add, add_comm b k, mul_pow]
    _ ≤ Real.log t * (Real.log t)^(k + b) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := (pow_succ' _ _).symm

private theorem comparisons (k b : ℕ) :
    ∀ᶠ t : ℝ in atTop,
      let d := k + b + 1
      let z := shift d t
      let N := lengthAt (↑(d * 2 : ℕ)) z
      t^2 ≤ 2 * (N : ℝ) ∧ (N : ℝ) ≤ t^2 ∧
      0 ≤ core z ∧ core (t^2) ≤ 2 * core z ∧
      t * (Real.log (t^2))^b ≤ fringe k z := by
  let d := k + b + 1
  filter_upwards [length_bounds d, eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2^(k + b))),
    (log_ratio d).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with t hN ht ht' hlarge hr
  have hl : 1 ≤ Real.log t := by linarith only [ht']
  have hl₀ := zero_lt_one.trans_le hl
  have hlo := Real.log_le_log ht (shift_ge d ht hl)
  have hup := ((div_lt_iff₀ hl₀).mp hr).le
  have hcore := core_bound ht' hlo hup
  exact ⟨hN.1, hN.2, hcore.1, hcore.2, fringe_bound k b ht (hl₀.trans_le hlo) hup hlarge⟩

private theorem survivors_subset {x x' N y : ℕ} (hx : x ≤ x') (hN : N ≤ y) (f : ℕ → ℕ) :
    survivors x' N f ⊆ survivors x y f := by
  intro m hm
  obtain ⟨hi, ha⟩ := mem_filter.mp hm
  obtain ⟨hl, hu⟩ := mem_Icc.mp hi
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu.trans hN⟩, ?_⟩
  intro p hp
  obtain ⟨hi', hp'⟩ := mem_filter.mp hp
  obtain ⟨hl', hu'⟩ := mem_Icc.mp hi'
  exact ha p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl', hu'.trans hx⟩, hp'⟩)

private theorem mass_transfer {C c z : ℝ} {y N k : ℕ}
    (hC : 0 < C) (hk : 4 * C ≤ c * (k : ℝ))
    (hN : (y : ℝ) ≤ 2 * (N : ℝ))
    (hz : 0 ≤ core z) (hy : core y ≤ 2 * core z)
    (hm : c * (k : ℝ) * core z ≤ trimWeight k z) :
    C * (y : ℝ) * core y ≤ (N : ℝ) * trimWeight k z := by
  calc
    _ ≤ C * (y : ℝ) * (2 * core z) := mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ C * (2 * (N : ℝ)) * (2 * core z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hC.le) (by positivity)
    _ = (N : ℝ) * (4 * C * core z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hk hz).trans hm)
      (Nat.cast_nonneg _)

/-- For every fixed cutoff exponent and coefficient, the lower bound holds
simultaneously for all residue assignments once the interval is long enough. -/
theorem strong_of_pruned (hm : BandMass) (hp : PrunedBound) : StrongSurvival := by
  intro b C hC
  obtain ⟨c, hc, hmass⟩ := hm
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * C / c)
  have hk₁ : 1 ≤ k := Nat.cast_pos.mp ((by positivity : 0 < 4 * C / c).trans hk)
  have hkC : 4 * C ≤ c * (k : ℝ) := by
    rw [mul_comm c]
    exact ((div_lt_iff₀ hc).mp hk).le
  let d := k + b + 1
  let a : ℝ := ↑(d * 2 : ℕ)
  have ha : 2 ≤ a := by
    unfold a
    exact_mod_cast (show 2 ≤ d * 2 by unfold d; omega)
  have ht : Tendsto (fun y : ℕ => Real.sqrt y) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hz := (tendsto_shift d).comp ht
  filter_upwards [ht.eventually (comparisons k b), hz.eventually (hmass k hk₁),
    hz.eventually (hp k hk₁ a ha)] with y hcomp hmass' hpruned
  intro f
  let z := shift d (Real.sqrt y)
  have hs : (Real.sqrt y)^2 = (y : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨hN, hN', hcore, hcore', hcut⟩ := hcomp
  rw [hs] at hN hN' hcore' hcut
  have hy : lengthAt a z ≤ y := Nat.cast_le.mp hN'
  have hx : ⌊Real.sqrt y * (Real.log y)^b⌋₊ ≤ ⌊fringe k z⌋₊ := Nat.floor_mono hcut
  exact (mass_transfer hC hkC hN hcore hcore' hmass').trans
    ((hpruned f).trans (Nat.cast_le.mpr (card_le_card (survivors_subset hx hy f))))

end PrimeCover.IntervalSieve
