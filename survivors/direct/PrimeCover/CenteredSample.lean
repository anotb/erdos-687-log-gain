/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Centered

@[expose] public section

/-! # Centred moments and the basic-test error

This applies the surplus bound to the unpinned sampling weights. The
normalisation of the point counts is given by the size of the fixed set
of small-prime survivors. The finite estimates have no hidden constants.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling

variable {w J r : ℝ} {T U E W : Finset ℕ} {F : Finset (Finset ℕ)} {m h : ℕ}

private theorem overlap_normalization (hw : 1 ≤ w) :
    (w ^ (1 / 4 : ℝ)) ^ (2 * U.card) = w ^ ((U.card : ℝ) / 2) := by
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hw)]
  push_cast
  congr 1
  ring

private theorem normalized_candidate_bound (hw : 1 ≤ w) (hJ : 0 ≤ J)
    (hpos : ∀ i ∈ U, 0 < (i : ℝ))
    (henv : modulusProd U ≤ J * w ^ ((U.card : ℝ) / 4)) :
    (w ^ (1 / 4 : ℝ)) ^ (2 * U.card) *
      ((1 + J / modulusProd U) / (∏ i ∈ U, sampleRate w i)) ≤ 2 * J := by
  have hw₀ := zero_lt_one.trans_le hw
  have hs := sample_step (S := ∅) (U := U) hw hJ (by simp)
    (by simpa using hpos) (by simpa using henv)
  have he : -(U.card : ℝ) / 2 = -((U.card : ℝ) / 2) := by ring
  have hprod : modulusProd ∅ = 1 := by simp [modulusProd]
  simp only [empty_union, card_empty, Nat.cast_zero, zero_div, Real.rpow_zero,
    mul_one, hprod, div_one, he, Real.rpow_neg hw₀.le] at hs
  rw [overlap_normalization hw, mul_comm, ← le_div_iff₀ (Real.rpow_pos_of_pos hw₀ _),
    div_eq_mul_inv (2 * J)]
  exact hs

private theorem normalized_baseline (hw : 1 ≤ w)
    (hprime : ∀ i ∈ T, w < (i : ℝ)) (hr : 0 ≤ r) (hrJ : r ≤ J) :
    (w ^ (1 / 4 : ℝ)) ^ (2 * (T ∩ W).card) * (r / modulusProd T) ≤
      J * (1 / modulusProd (T \ W)) := by
  have hw₀ := zero_lt_one.trans_le hw
  have hp : 0 < modulusProd T := prod_pos fun i hi => hw₀.trans (hprime i hi)
  have hv : 0 < modulusProd (T \ W) :=
    prod_pos fun i hi => hw₀.trans (hprime i (sdiff_subset hi))
  have hl : (w ^ (1 / 4 : ℝ)) ^ (2 * (T ∩ W).card) ≤ modulusProd (T ∩ W) := by
    rw [overlap_normalization hw]
    have hcast : ((T ∩ W).card : ℝ) / 2 ≤ (T ∩ W).card := by
      have := Nat.cast_nonneg (α := ℝ) (T ∩ W).card
      linarith
    refine (Real.rpow_le_rpow_of_exponent_le hw hcast).trans ?_
    rw [Real.rpow_natCast, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => hw₀.le) (fun i hi => (hprime i (inter_subset_left hi)).le)
  have hmul : modulusProd (T \ W) * modulusProd (T ∩ W) = modulusProd T := by
    unfold modulusProd
    rw [← prod_union (disjoint_sdiff_inter T W), sdiff_union_inter]
  calc
    _ ≤ modulusProd (T ∩ W) * (J / modulusProd T) :=
      mul_le_mul hl (div_le_div_of_nonneg_right hrJ hp.le) (div_nonneg hr hp.le)
        (by unfold modulusProd; positivity)
    _ = _ := by
      field_simp
      rw [← hmul]
      ring

variable {Ω A : Type*} {B : Finset Ω} {p : Ω → ℝ} {obs : ℕ → Ω → A}
  {Y : Finset ℕ → Ω → ℝ}

private theorem normalized_centered_step (hw : 1 ≤ w)
    (hr : 0 ≤ r) (hrJ : r ≤ J) (hprime : ∀ i ∈ T, w < (i : ℝ))
    (hp : ∀ x ∈ B, 0 ≤ p x) (hY : ∀ x ∈ B, 0 ≤ Y T x)
    (henv : modulusProd (T ∩ W) ≤ J * w ^ (((T ∩ W).card : ℝ) / 4))
    {Z : Ω → ℝ} (hZ : ∀ x ∈ B, 0 ≤ Z x)
    (hcount : (∑ x ∈ B, p x * Z x * Y T x) ≤
      ((1 + J / modulusProd (T ∩ W)) / (∏ i ∈ T ∩ W, sampleRate w i)) *
        (1 / modulusProd (T \ W)) * ∑ x ∈ B, p x * Z x) :
    (w ^ (1 / 4 : ℝ)) ^ (2 * (T ∩ W).card) *
      (∑ x ∈ B, p x * Z x * |Y T x - r / modulusProd T|) ≤
      3 * J * (1 / modulusProd (T \ W)) * ∑ x ∈ B, p x * Z x := by
  have hw₀ := zero_lt_one.trans_le hw
  let c := (w ^ (1 / 4 : ℝ)) ^ (2 * (T ∩ W).card)
  let d := (1 + J / modulusProd (T ∩ W)) / (∏ i ∈ T ∩ W, sampleRate w i)
  let k := 1 / modulusProd (T \ W)
  let M := ∑ x ∈ B, p x * Z x
  have hc : 0 ≤ c := by unfold c; positivity
  have hk : 0 ≤ k := by unfold k modulusProd; positivity
  have hM : 0 ≤ M := sum_nonneg fun x hx => mul_nonneg (hp x hx) (hZ x hx)
  have hraw : c * d ≤ 2 * J := normalized_candidate_bound hw (hr.trans hrJ)
    (fun i hi => hw₀.trans (hprime i (inter_subset_left hi))) henv
  have hbase : c * (r / modulusProd T) ≤ J * k :=
    normalized_baseline hw hprime hr hrJ
  have ha : 0 ≤ r / modulusProd T := by unfold modulusProd; positivity
  calc
    _ ≤ c * ∑ x ∈ B, p x * Z x * (Y T x + r / modulusProd T) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ?_) hc
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp x hx) (hZ x hx))
      simpa only [abs_of_nonneg ha, abs_of_nonneg (hY x hx)] using
        abs_sub (Y T x) (r / modulusProd T)
    _ ≤ c * (d * k * M + M * (r / modulusProd T)) := by
      refine mul_le_mul_of_nonneg_left ?_ hc
      simp_rw [mul_add, sum_add_distrib]
      rw [← sum_mul B (fun x => p x * Z x) (r / modulusProd T)]
      exact add_le_add_left hcount _
    _ = (c * d * k + c * (r / modulusProd T)) * M := by ring
    _ ≤ (2 * J * k + J * k) * M := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hraw hk) hbase) hM
    _ = _ := by unfold k M; ring

/-- A bound at every even order from the single-step CRT estimate and
the mean on disjoint coordinates. The conditional laws are tested
against functions of at most h*m revealed coordinates. -/
theorem centered_moment_of_count (hw : 1 ≤ w) (hr : 0 ≤ r) (hrJ : r ≤ J)
    (heven : Even h) (hprime : ∀ i ∈ E, w < (i : ℝ))
    (hp : ∀ x ∈ B, 0 ≤ p x) (hB : ∑ x ∈ B, p x = 1)
    (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (hY : ∀ T ∈ F, ∀ x ∈ B, 0 ≤ Y T x)
    (hobs : ∀ T ∈ F, readsOnly obs T (Y T))
    (henv : ∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ J * w ^ ((U.card : ℝ) / 4))
    (hmean : ∀ W ⊆ E, W.card ≤ h * m → ∀ T ∈ F, Disjoint T W →
      ∀ Z : Ω → ℝ, readsOnly obs W Z →
      ∑ x ∈ B, p x * Z x * Y T x = (∑ x ∈ B, p x * Z x) * (r / modulusProd T))
    (hcount : ∀ W ⊆ E, W.card ≤ h * m → ∀ Z : Ω → ℝ, (∀ x ∈ B, 0 ≤ Z x) →
      readsOnly obs W Z → ∀ T ∈ F,
      (∑ x ∈ B, p x * Z x * Y T x) ≤
        ((1 + J / modulusProd (T ∩ W)) / (∏ i ∈ T ∩ W, sampleRate w i)) *
          (1 / modulusProd (T \ W)) * ∑ x ∈ B, p x * Z x) :
    (∑ x ∈ B, p x * |(∑ T ∈ F, Y T x) - r * reciprocalSum F| ^ h) ≤
      (3 * J * (2 ^ (h * m) * ∏ i ∈ E, (1 + 1 / (i : ℝ))) / w ^ (1 / 4 : ℝ)) ^ h := by
  let L := 3 * J * (2 ^ (h * m) * ∏ i ∈ E, (1 + 1 / (i : ℝ)))
  let D := fun T x => Y T x - r / modulusProd T
  have hJ := hr.trans hrJ
  have hcen (x : Ω) : (∑ T ∈ F, Y T x) - r * reciprocalSum F = ∑ T ∈ F, D T x := by
    unfold D reciprocalSum
    rw [sum_sub_distrib, mul_sum]
    simp only [← mul_div_assoc, mul_one, modulusProd]
  simp_rw [hcen]
  refine centered_moment (obs := obs) (Y := D) (L := L) heven
    (Real.one_le_rpow hw (by norm_num)) (by unfold L; positivity) hp hB hF hm ?_ ?_ ?_
  · intro T hT x y hxy
    unfold D
    rw [hobs T hT x y hxy]
  · intro W hW hcard T hT hd Z hrz
    simp only [D, mul_sub, sum_sub_distrib]
    rw [hmean W hW hcard T hT hd Z hrz, sum_mul, sub_self]
  · intro W hW hcard Z hZ hread
    have hz : 0 ≤ ∑ x ∈ B, p x * Z x :=
      sum_nonneg fun x hx => mul_nonneg (hp x hx) (hZ x hx)
    calc
      _ ≤ ∑ T ∈ F, 3 * J * (1 / modulusProd (T \ W)) * ∑ x ∈ B, p x * Z x :=
        sum_le_sum fun T hT => normalized_centered_step hw hr hrJ
          (fun i hi => hprime i (hF T hT hi)) hp (hY T hT)
          (henv T hT _ inter_subset_left) hZ (hcount W hW hcard Z hZ hread T hT)
      _ = 3 * J * (∑ T ∈ F, 1 / modulusProd (T \ W)) * ∑ x ∈ B, p x * Z x := by
        rw [← sum_mul, ← mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (fresh_sum_le hF hcard) (by positivity)) hz

end PrimeCover.Sampling
