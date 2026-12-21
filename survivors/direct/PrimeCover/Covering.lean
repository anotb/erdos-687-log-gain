/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Statement

@[expose] public section

/-! # From pointwise survivor and interval bounds to the two asymptotic bounds

The estimates here apply to all assignments. We pass from real to natural cutoffs
only after the lower bound on the number of survivors is strictly positive.
-/

noncomputable section

open Filter Asymptotics

namespace PrimeCover

theorem covered_iff_survivors_empty {x y : ℕ} :
    Covered x y ↔ ∃ f : ℕ → ℕ, survivors x y f = ∅ := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, Finset.eq_empty_of_forall_notMem ?_⟩
    intro m hm
    obtain ⟨hm', havoid⟩ := Finset.mem_filter.mp hm
    obtain ⟨p, hpx, hp, hmp⟩ := hf m hm'
    exact havoid p (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpx⟩, hp⟩) hmp
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    intro m hm
    by_contra h
    have hmem : m ∈ survivors x y f := by
      refine Finset.mem_filter.mpr ⟨hm, ?_⟩
      intro p hp hmp
      obtain ⟨hi, hprime⟩ := Finset.mem_filter.mp hp
      exact h ⟨p, (Finset.mem_Icc.mp hi).2, hprime, hmp⟩
    rw [hf] at hmem
    exact Finset.notMem_empty m hmem

theorem covered_mono_right {x y N : ℕ} (h : Covered x y) (hle : N ≤ y) :
    Covered x N := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun m hm => hf m ?_⟩
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hm
  exact Finset.mem_Icc.mpr ⟨h₁, h₂.trans hle⟩

theorem covered_lt_of_all_survive {x y N : ℕ}
    (hs : ∀ f : ℕ → ℕ, 0 < (survivors x N f).card) (hy : Covered x y) :
    y < N := by
  by_contra! hle
  obtain ⟨f, hf⟩ := covered_iff_survivors_empty.mp (covered_mono_right hy hle)
  exact (Finset.not_nonempty_iff_eq_empty.mpr hf) (Finset.card_pos.mp (hs f))

theorem V₀_pos (z : ℝ) : 0 < V₀ z := by
  refine Finset.prod_pos ?_
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2
  have h₁ : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  exact sub_pos.mpr ((div_lt_iff₀ (zero_lt_one.trans h₁)).mpr (by simpa using h₁))

theorem tendsto_w_atTop : Tendsto w atTop atTop := by
  refine ((tendsto_exp_div_rpow_atTop 2).comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp only [Function.comp_apply, w, Real.rpow_two, Real.exp_log (Real.log_pos hx)]

theorem tendsto_scale_atTop (a : ℝ) : Tendsto (scale a) atTop atTop := by
  refine ((tendsto_exp_mul_div_rpow_atTop a 2 zero_lt_two).comp
    Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, scale, two_mul, Real.exp_add, Real.exp_log hx, sq]

theorem scale_anti {a b x : ℝ} (hx : 1 ≤ Real.log x) (hab : a ≤ b) :
    scale b x ≤ scale a x :=
  div_le_div_of_nonneg_left (sq_nonneg x) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) a)
    (Real.rpow_le_rpow_of_exponent_le hx hab)

/-- Restrict the quantitative bound to natural cutoffs and extract one survivor. -/
theorem eventually_all_survive (hs : Survival) (a : ℝ) (ha : 2 ≤ a) :
    ∀ᶠ x : ℕ in atTop, ∀ f : ℕ → ℕ, 0 < (survivors x (lengthAt a x) f).card := by
  obtain ⟨c, hc, H⟩ := hs
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hcast.eventually (H a ha),
    hcast.eventually (tendsto_w_atTop.eventually (eventually_gt_atTop 1)),
    hcast.eventually ((tendsto_scale_atTop a).eventually (eventually_ge_atTop 1)),
    hcast.eventually (eventually_gt_atTop 1)] with x hx hw hscale hx₁
  intro f
  have hB : 0 < B x := div_pos (Real.log_pos hx₁) (Real.log_pos hw)
  have hlen : 0 < lengthAt a x := Nat.floor_pos.mpr hscale
  have hreal : 0 < ((survivors x (lengthAt a x) f).card : ℝ) := by
    have h := hx f
    rw [Nat.floor_natCast] at h
    exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos hc (by exact_mod_cast hlen))
      (V₀_pos _)) (pow_pos hB 2)) h
  exact_mod_cast hreal

/-- For small exponents the stronger estimate at exponent two suffices. -/
theorem coveringDirect_of_survival : Survival → CoveringDirect := by
  intro H a _
  let b := max a 2
  have hb : 2 ≤ b := le_max_right _ _
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_all_survive H b hb, hlog.eventually (eventually_ge_atTop 1)]
    with x hs hx
  intro y hy
  have hcast : (y : ℝ) < lengthAt b x := Nat.cast_lt.mpr (covered_lt_of_all_survive hs hy)
  have hnn : 0 ≤ scale b x :=
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hx) _)
  exact hcast.trans_le ((Nat.floor_le hnn).trans (scale_anti hx (le_max_left _ _)))

theorem covered_zero (x : ℕ) : Covered x 0 := by
  refine ⟨fun _ => 0, ?_⟩
  intro m hm
  obtain ⟨h₁, h₀⟩ := Finset.mem_Icc.mp hm
  exact False.elim (Nat.not_succ_le_zero 0 (h₁.trans h₀))

/-- A direct bound makes the set defining the supremum nonempty and bounded. -/
theorem covering_of_direct : CoveringDirect → Covering := by
  intro H a ha
  refine IsBigO.of_bound 1 ?_
  filter_upwards [H a ha] with x hx
  have hbd : BddAbove {y : ℕ | Covered x y} :=
    ⟨lengthAt a x, fun y hy => Nat.le_floor (hx y hy).le⟩
  have hcovered : Covered x (Y x) := Nat.sSup_mem ⟨0, covered_zero x⟩ hbd
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), one_mul, Real.norm_eq_abs]
  exact (hx _ hcovered).le.trans (le_abs_self _)

/-- An actual Jacobsthal witness gives the corresponding bound on the infimum. -/
theorem jacobsthal_of_direct : JacobsthalDirect → Jacobsthal := by
  intro H b hb
  obtain ⟨C, hC, HC⟩ := H b hb
  refine IsBigO.of_bound C ?_
  filter_upwards [HC] with k hk
  obtain ⟨m, hm, hml⟩ := hk
  have hhm : h k ≤ m := Nat.sInf_le (s := {l : ℕ | IsJacobsthalBound k l}) hm
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
  exact (Nat.cast_le.mpr hhm).trans (hml.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le))

end PrimeCover
