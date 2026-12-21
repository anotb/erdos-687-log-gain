/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelMGF
public import PrimeCover.InteriorSupport

@[expose] public section

/-! # Deterministic start of the small-prime exposure

The dimension-one progression estimate is used only at d = 1, before
the random part of the exposure. Continuity of w transfers it from
the original parameter to arbitrary sufficiently large real cutoffs.
-/

open Finset Filter
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel
open scoped Classical Topology
open SieveTree

def small (y : ℝ) := primesUpTo ⌊y⌋₊
def factor (y : ℝ) := ∏ i ∈ small y, (1 - 1 / (i:ℝ))

theorem lift_w {D : ℝ → Prop} (h : ∀ᶠ z : ℝ in atTop, D (w z)) :
    ∀ᶠ y : ℝ in atTop, D y := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (h.and (Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1)))
  filter_upwards [eventually_ge_atTop (w a)] with y hy
  obtain ⟨b, hb, hby⟩ := ((eventually_ge_atTop a).and
    (tendsto_w_atTop.eventually (eventually_ge_atTop y))).exists
  have hlog (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < Real.log x := (ha x hx.1).2
  have hcont : ContinuousOn Real.log (Set.Icc a b) :=
    continuousOn_id.log (by
      intro x hx
      change x ≠ 0
      rintro rfl
      have := hlog 0 hx
      norm_num at this)
  have hw : ContinuousOn w (Set.Icc a b) := by
    refine hcont.div ((hcont.log (fun x hx => (zero_lt_one.trans (hlog x hx)).ne')).pow 2) ?_
    exact fun x hx => pow_ne_zero _ (Real.log_pos (hlog x hx)).ne'
  obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc hb hw (show y ∈ Set.Icc (w a) (w b) from ⟨hy,hby⟩)
  exact (ha z hz.1).1

theorem early_sift (hs : Interior.InputSieve) {η : ℝ} (hη : 0 < η) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ y : ℝ in atTop, ∀ N : ℕ, y ^ q ≤ N → ∀ a : ℕ → ℕ,
      |((sift (small y) N a).card:ℝ) - N * factor y| ≤ η * (N * factor y) := by
  obtain ⟨C, hc, hC⟩ := hs
  obtain ⟨q, hq⟩ := exists_nat_gt (192 * Real.log (C / η) + 1)
  let m := q+1
  have hm : (1:ℝ) ≤ m := by unfold m; norm_num
  have hconst : C * Real.exp (-(m:ℝ) / 192) ≤ η := by
    have hlog : Real.log (C/η) ≤ (m:ℝ)/192 := by
      unfold m
      push_cast
      linarith
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm η]
    exact (div_le_iff₀ hη).mp ((Real.log_le_iff_le_exp (by positivity)).mp hlog)
  refine ⟨m, Nat.succ_pos _, lift_w ?_⟩
  filter_upwards [hC, tendsto_w_atTop.eventually (eventually_gt_atTop 1)] with z hz hw
  intro N hN a
  have hw₀ := zero_lt_one.trans hw
  have hn : 0 < (N:ℝ) := (pow_pos hw₀ m).trans_le hN
  have hratio : (m:ℝ) ≤ Real.log (N:ℝ) / Real.log (w z) := by
    rw [le_div_iff₀ (Real.log_pos hw), ← Real.log_pow]
    exact Real.log_le_log (pow_pos hw₀ m) hN
  have horig := hz N 1 a (by exact_mod_cast hn) (by decide) (by simp)
    (by simp) (by simpa using hm.trans hratio)
  have he : |((sift (small (w z)) N a).card:ℝ) / (N * factor (w z)) - 1| ≤ η := by
    have hh : |((sift (small (w z)) N a).card:ℝ) / (N * factor (w z)) - 1| ≤
        C * Real.exp (-(Real.log N / Real.log (w z)) / 192) := by
      have hx : sift (small (w z)) N a = survivors ⌊w z⌋₊ N a := by
        ext j
        rw [sift, survivors, mem_filter, mem_filter]
        rfl
      rw [hx]
      simpa [modulusPoints, factor, small, V₀] using horig
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hc.le).trans hconst)
  have hf : 0 < (N:ℝ) * factor (w z) := mul_pos hn (V₀_pos z)
  rw [div_sub_one hf.ne', abs_div, abs_of_pos hf] at he
  exact (div_le_iff₀ hf).mp he

theorem small_mono {y z : ℝ} (h : y ≤ z) : small y ⊆ small z :=
  filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono h))

theorem small_band {y z : ℝ} (hy : 1 < y) {q : ℕ} (hz : z = y^q) :
    ∀ i ∈ small z \ small y, i.Prime ∧ y < (i:ℝ) ∧ (i:ℝ) ≤ y ^ (q+1) := by
  intro i hi
  obtain ⟨h, hnot⟩ := mem_sdiff.mp hi
  obtain ⟨hc, hp⟩ := mem_filter.mp h
  refine ⟨hp, ?_, ?_⟩
  · by_contra! hle
    exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, Nat.le_floor hle⟩, hp⟩)
  · have hz₀ : 0 ≤ z := hz.symm ▸ pow_nonneg (zero_le_one.trans hy.le) _
    exact (Nat.cast_le.mpr (mem_Icc.mp hc).2).trans ((Nat.floor_le hz₀).trans
      (hz.le.trans (pow_le_pow_right₀ hy.le (Nat.le_succ _))))

theorem factor_lower_root (q : ℕ) (hq : 0 < q) :
    ∀ᶠ y : ℝ in atTop, 1 / y ^ 2 ≤ factor (y^q) := by
  let C := Real.exp (2 * ((q:ℝ)+1))
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (C^2),
    lift_w (D := fun y => 1/y ≤ factor y)
      (by filter_upwards [tendsto_w_atTop.eventually (eventually_ge_atTop 1)] with z hz
          exact euler_lower hz)] with y hy hlarge hlow
  have hsub := small_mono (show y ≤ y^q by simpa using pow_le_pow_right₀ hy.le hq)
  let P := small (y ^ q) \ small y
  have hP := small_band hy (q := q) rfl
  have hprod : (∏ i ∈ P, (1 + 1/(i:ℝ))) ≤ C :=
    (product_le_exp_sum P).trans (Real.exp_le_exp.mpr (band_reciprocal hy q P hP))
  have hlo : 1 / y ≤ ∏ k ∈ P, (1 - 1/(k:ℝ)) := by
    have hf : 0 ≤ ∏ k ∈ P, (1 - 1/(k:ℝ)) :=
      prod_nonneg fun k hk => sub_nonneg.mpr
        ((one_div_le_one_div_of_le zero_lt_one (hy.trans (hP k hk).2.1).le).trans (by simp))
    rw [div_le_iff₀ (zero_lt_one.trans hy)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hprod 2).trans hlarge) hf)
    rw [← prod_pow, ← prod_mul_distrib]
    refine le_trans (le_of_eq (prod_const_one (s := P) (M := ℝ)).symm)
      (prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_)
    have h : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
    have h0 : (0 : ℝ) < p := by linarith
    field_simp
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr h) h0.le]
  unfold factor
  rw [← prod_sdiff hsub, sq, ← one_div_mul_one_div]
  have h0 := (one_div_pos.mpr (zero_lt_one.trans hy)).le
  exact mul_le_mul hlo hlow h0 (h0.trans hlo)

theorem exp_decay {η : ℝ} (hη : 0 < η) (C : ℝ) (d : ℕ) :
    ∀ᶠ y : ℝ in atTop, 2 * Real.exp (C - η * y) ≤ 1 / y ^ d := by
  have ht := (Real.tendsto_exp_div_pow_atTop d).comp (tendsto_id.const_mul_atTop hη)
  filter_upwards [ht.eventually (eventually_ge_atTop (2 * Real.exp C / η^d)),
    eventually_gt_atTop 0] with y hy hy₀
  change 2 * Real.exp C / η^d ≤ Real.exp (η*y) / (η*y)^d at hy
  rw [mul_pow] at hy
  rw [Real.exp_sub, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp at hy
  simpa [mul_assoc, mul_comm, mul_left_comm] using hy

end NullModel

end PrimeCover.Sampling
