/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Reference
public import PrimeCover.Covering

@[expose] public section

/-! # Depth of an admitted subtree

The first child uses the size of the reference length. At subsequent
steps the even-node admission rule supplies the required room. Every
prime chosen consumes more than one unit of the residual parameter.
-/

noncomputable section
open Filter
namespace PrimeCover.SieveTree

inductive Included (f : ℕ → ℕ) (z : ℝ) (N : ℕ) : Node → Prop
  | base : Included f z N (root f ⌊w z⌋₊ ⌊z⌋₊ N)
  | step {v : Node} {p : ℕ} : Included f z N v → p ∈ children (admission z) v →
      Included f z N (child f v p)

def initialGap (z : ℝ) : ℝ :=
  Real.log (lengthAt 2 z : ℝ) / Real.log (w z) + 1.99

@[simp] theorem residual_root (z : ℝ) (f : ℕ → ℕ) (small x N : ℕ) :
    residual z (root f small x N) = initialGap z := by
  simp [residual, initialGap, root]

/-- This hypothesis keeps the root and its immediate children above any fixed K. -/
structure LargeAt (K : ℕ) (z : ℝ) : Prop where
  one_lt : 1 < z
  one_lt_w : 1 < w z
  ref_pos : 0 < lengthAt 2 z
  room : B z + (K : ℝ) + 2 ≤ initialGap z

/-- In particular the floor in the reference length is harmless. -/
theorem eventually_LargeAt (K : ℕ) : ∀ᶠ z : ℝ in atTop, LargeAt K z := by
  have hdiv : Tendsto (fun z : ℝ => z / (Real.log z) ^ (K + 3)) atTop atTop := by
    refine ((tendsto_exp_div_rpow_atTop ((K + 3 : ℕ) : ℝ)).comp
      Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    simp only [Function.comp_apply, Real.exp_log hz, Real.rpow_natCast]
  filter_upwards [eventually_gt_atTop 1, tendsto_w_atTop.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    hdiv.eventually (eventually_ge_atTop 2)] with z hz hw hll htwo
  have hz₀ : 0 < z := zero_lt_one.trans hz
  have hw₀ : 0 < w z := zero_lt_one.trans hw
  have hl : 0 < Real.log z := Real.log_pos hz
  have hwl : w z ≤ Real.log z := div_le_self hl.le (one_le_pow₀ hll)
  have hbig : 2 * (Real.log z) ^ (K + 3) ≤ z :=
    (le_div_iff₀ (pow_pos hl _)).mp htwo
  have hscale : 2 * (z * w z ^ (K + 1)) ≤ scale 2 z := by
    rw [scale, Real.rpow_two]
    apply (le_div_iff₀ (pow_pos hl _)).mpr
    calc
      _ ≤ 2 * (z * (Real.log z) ^ (K + 1)) * (Real.log z) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₀.le hwl _) hz₀.le) zero_le_two)
          (sq_nonneg _)
      _ = z * (2 * (Real.log z) ^ (K + 3)) := by
        rw [show K + 3 = (K + 1) + 2 by rfl, pow_add]
        ring
      _ ≤ z * z := mul_le_mul_of_nonneg_left hbig hz₀.le
      _ = z ^ 2 := (sq z).symm
  have hge : 1 ≤ z * w z ^ (K + 1) := one_le_mul_of_one_le_of_one_le hz.le (one_le_pow₀ hw.le)
  have hN : z * w z ^ (K + 1) ≤ (lengthAt 2 z : ℝ) := by
    unfold lengthAt
    linarith [Nat.lt_floor_add_one (scale 2 z)]
  have hpos : 0 < lengthAt 2 z := Nat.cast_pos.mp (zero_lt_one.trans_le (hge.trans hN))
  refine ⟨hz, hw, hpos, ?_⟩
  have hlog := Real.log_le_log (mul_pos hz₀ (pow_pos hw₀ _)) hN
  rw [Real.log_mul hz₀.ne' (pow_pos hw₀ _).ne', Real.log_pow, Nat.cast_succ] at hlog
  have hrat := div_le_div_of_nonneg_right hlog (Real.log_pos hw).le
  rw [add_div, mul_div_cancel_right₀ _ (Real.log_pos hw).ne'] at hrat
  unfold initialGap B
  linarith

variable {K N : ℕ} {z : ℝ} {f : ℕ → ℕ} {v : Node} {p : ℕ}

private theorem exponent_mono (hw : 1 < w z) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    exponent z p ≤ exponent z q :=
  div_le_div_of_nonneg_right
    (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hpq)) (Real.log_pos hw).le

/-- The root has enough room for its first step. For later even vertices
the stronger double-exponent test is also present. -/
structure Safe (z : ℝ) (v : Node) : Prop where
  prod_pos : 0 < v.path.prod
  large : ∀ p ∈ v.available, w z < (p : ℝ)
  floor : 2 ≤ residual z v
  room : Even v.path.length → ∀ p ∈ v.available, exponent z p + 2 ≤ residual z v
  double : v.path ≠ [] → Even v.path.length →
    ∀ p ∈ v.available, 2 * exponent z p ≤ residual z v

theorem root_available_le (hz : LargeAt K z)
    (hp : p ∈ (root f ⌊w z⌋₊ ⌊z⌋₊ N).available) : exponent z p ≤ B z := by
  obtain ⟨hp', _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hi, pp⟩ := Finset.mem_filter.mp hp'
  have hz₀ : 0 < z := zero_lt_one.trans hz.one_lt
  have hle : (p : ℝ) ≤ z := (Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2).trans (Nat.floor_le hz₀.le)
  exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr pp.pos) hle)
    (Real.log_pos hz.one_lt_w).le

theorem safe_root (hz : LargeAt K z) (f : ℕ → ℕ) (N : ℕ) :
    Safe z (root f ⌊w z⌋₊ ⌊z⌋₊ N) := by
  have hb : 0 < B z := div_pos (Real.log_pos hz.one_lt) (Real.log_pos hz.one_lt_w)
  have hk : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  refine ⟨by simp [root], ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (Nat.floor_lt (zero_lt_one.trans hz.one_lt_w).le).mp (Finset.mem_filter.mp hp).2
  · rw [residual_root]
    linarith [hz.room]
  · intro _ p hp
    rw [residual_root]
    linarith [hz.room, root_available_le hz hp]
  · intro h
    exact False.elim (h rfl)

theorem Safe.prime_pos (hv : Safe z v) (hw : 1 < w z) (hp : p ∈ v.available) : 0 < p :=
  Nat.cast_pos.mp ((zero_lt_one.trans hw).trans (hv.large p hp))

theorem Safe.exponent_gt (hv : Safe z v) (hw : 1 < w z) (hp : p ∈ v.available) :
    1 < exponent z p :=
  (one_lt_div (Real.log_pos hw)).mpr
    (Real.log_lt_log (zero_lt_one.trans hw) (hv.large p hp))

theorem Safe.step (hv : Safe z v) (hz : LargeAt K z) (f : ℕ → ℕ)
    (hp : p ∈ children (admission z) v) : Safe z (child f v p) := by
  have ha := children_subset (admission z) v hp
  have hp₀ := hv.prime_pos hz.one_lt_w ha
  have had : Odd v.path.length → H₀ (exponent z p) ≤ residual z (child f v p) :=
    fun ho => ((odd_child_iff f ho hz.ref_pos hv.prod_pos hp₀).mp hp).2
  have hbound : Even (child f v p).path.length →
      ∀ t ∈ (child f v p).available, H₀ (exponent z t) ≤ residual z (child f v p) := by
    intro he t ht
    have ho : Odd v.path.length := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he)
    obtain ⟨hta, htp⟩ := Finset.mem_filter.mp ht
    have hle := exponent_mono hz.one_lt_w (hv.prime_pos hz.one_lt_w hta) htp.le
    refine le_trans ?_ (had ho)
    exact max_le_max (mul_le_mul_of_nonneg_left hle zero_le_two) (add_le_add_left hle 2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos hp₀ hv.prod_pos
  · intro t ht
    exact hv.large t (Finset.mem_filter.mp ht).1
  · rcases Nat.even_or_odd v.path.length with he | ho
    · rw [residual_child f hz.ref_pos hv.prod_pos hp₀]
      linarith [hv.room he p ha]
    · have h := (le_max_right _ _).trans (had ho)
      linarith [hv.exponent_gt hz.one_lt_w ha]
  · exact fun he t ht => (le_max_right _ _).trans (hbound he t ht)
  · exact fun _ he t ht => (le_max_left _ _).trans (hbound he t ht)

theorem Included.safe (hv : Included f z N v) (hz : LargeAt K z) : Safe z v := by
  induction hv with
  | base => exact safe_root hz f N
  | step _ hp ih => exact ih.step hz f hp

theorem Safe.endsBy (hv : Safe z v) (hz : LargeAt K z) (f : ℕ → ℕ)
    {n : ℕ} (hn : residual z v ≤ (n : ℝ) + 2) :
    EndsBy f (admission z) n v := by
  induction n generalizing v with
  | zero =>
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    have ha := children_subset (admission z) v hp
    have hs := (hv.step hz f hp).floor
    rw [residual_child f hz.ref_pos hv.prod_pos (hv.prime_pos hz.one_lt_w ha)] at hs
    rw [Nat.cast_zero] at hn
    linarith [hv.exponent_gt hz.one_lt_w ha]
  | succ n ih =>
    intro p hp
    have ha := children_subset (admission z) v hp
    refine ih (hv.step hz f hp) ?_
    rw [residual_child f hz.ref_pos hv.prod_pos (hv.prime_pos hz.one_lt_w ha)]
    rw [Nat.cast_succ] at hn
    linarith [hv.exponent_gt hz.one_lt_w ha]

theorem eventually_included_depth (K : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ (f : ℕ → ℕ) (N : ℕ) (v : Node),
      Included f z N v → residual z v ≤ K → EndsBy f (admission z) (K + 1) v := by
  filter_upwards [eventually_LargeAt K] with z hz
  intro f N v hv hr
  refine (hv.safe hz).endsBy hz f ?_
  rw [Nat.cast_succ]
  linarith

/-- A nonroot even step retains half the residual parameter, and a step
from odd depth retains two thirds. -/
theorem Safe.step_bounds (hv : Safe z v) (hz : LargeAt K z) (f : ℕ → ℕ)
    (hne : v.path ≠ []) (hp : p ∈ children (admission z) v) :
    (Even v.path.length → residual z v ≤ 2 * residual z (child f v p)) ∧
    (Odd v.path.length → 2 * residual z v ≤ 3 * residual z (child f v p)) := by
  have ha := children_subset (admission z) v hp
  have hp₀ := hv.prime_pos hz.one_lt_w ha
  have hs := residual_child f hz.ref_pos hv.prod_pos hp₀
  constructor
  · intro he
    linarith [hv.double hne he p ha]
  · intro ho
    have had := ((odd_child_iff f ho hz.ref_pos hv.prod_pos hp₀).mp hp).2
    have hm : 2 * exponent z p ≤ residual z (child f v p) := (le_max_left _ _).trans had
    linarith

/-- The factor of three for two successive steps applies starting
at either parity below the root. -/
theorem Safe.two_steps (hv : Safe z v) (hz : LargeAt K z) (f : ℕ → ℕ)
    (hne : v.path ≠ []) (hp : p ∈ children (admission z) v) {q : ℕ}
    (hq : q ∈ children (admission z) (child f v p)) :
    residual z v ≤ 3 * residual z (child f (child f v p) q) := by
  have h₁ := hv.step_bounds hz f hne hp
  have h₂ := (hv.step hz f hp).step_bounds hz f (by simp [child]) hq
  rcases Nat.even_or_odd v.path.length with he | ho
  · have ho' : Odd (child f v p).path.length :=
      Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr he)
    exact (h₁.1 he).trans (h₂.2 ho')
  · have he' : Even (child f v p).path.length :=
      Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ho)
    linarith [h₁.2 ho, h₂.1 he']

/-- The first crossing of the cutoff K cannot occur at the first prime.
Its last exponent is bounded by the remaining gap, which is greater than K/3. -/
theorem entry_bounds (hv : Included f z N v) (hz : LargeAt K z)
    (hp : p ∈ children (admission z) v)
    (hbefore : (K : ℝ) < residual z v) (hafter : residual z (child f v p) ≤ K) :
    v.path ≠ [] ∧ (K : ℝ) / 3 < residual z (child f v p) ∧
      exponent z p ≤ residual z (child f v p) := by
  have hs := hv.safe hz
  have ha := children_subset (admission z) v hp
  have hr := residual_child f hz.ref_pos hs.prod_pos (hs.prime_pos hz.one_lt_w ha)
  have hne : v.path ≠ [] := by
    intro he
    cases hv with
    | base =>
      rw [residual_root] at hr
      linarith [hz.room, root_available_le hz ha]
    | step _ _ => simp [child] at he
  have hstep := hs.step_bounds hz f hne hp
  have h₀ := (hs.step hz f hp).floor
  refine ⟨hne, ?_⟩
  rcases Nat.even_or_odd v.path.length with he | ho
  · constructor <;> linarith [hstep.1 he]
  · constructor <;> linarith [hstep.2 ho]

end PrimeCover.SieveTree
