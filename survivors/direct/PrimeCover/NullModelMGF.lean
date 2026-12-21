/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelExposure

@[expose] public section

/-! # Exponential concentration after an initial small-prime sift

The exposure increment at i is bounded by 2N/i. When (2Nt)² ≤ i,
the quadratic remainder of the exponential at this increment is ≤ 1/i.
The linear term cancels against the past by the exposure identity.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel
open scoped Classical

variable {E W S : Finset ℕ} {i N : ℕ} {t : ℝ}

private theorem exp_increment {d : ℝ} (hi : 1 < (i:ℝ))
    (hd : |d| ≤ 2 * N / (i:ℝ)) (ht : (2 * N * t) ^ 2 ≤ (i:ℝ)) :
    Real.exp (t*d) ≤ Real.exp (1/(i:ℝ)) + t*d := by
  have hi0 := zero_lt_one.trans hi
  have hsq : (t*d)^2 ≤ 1/(i:ℝ) := by
    calc
      _ = (|t| * |d|)^2 := by rw [← abs_mul, sq_abs]
      _ ≤ (|t| * (2 * N / (i:ℝ)))^2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hd (abs_nonneg t)) 2
      _ = (2 * N * t)^2 / (i:ℝ)^2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ (i:ℝ) / (i:ℝ)^2 := div_le_div_of_nonneg_right ht (sq_nonneg _)
      _ = _ := by field_simp
  have h1 : 1 / (i:ℝ) ≤ 1 := (div_le_one hi0).mpr hi.le
  have habs : |t*d| ≤ 1 := by nlinarith [sq_abs (t*d)]
  linarith [(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le habs),
    Real.add_one_le_exp (1/(i:ℝ))]

theorem loaded_exp_step (hE : ∀ k ∈ E, 1 < (k:ℝ)) (hi : i ∈ E) (hf : i ∉ W)
    (hN : (i:ℝ) ≤ N) (ht : (2 * N * t) ^ 2 ≤ (i:ℝ)) (hs : S ⊆ W) :
    (∑ x ∈ worlds E, density E 1 x *
      Real.exp (t * (loaded E (insert i W) N x - loaded E S N x))) ≤
    (∑ x ∈ worlds E, density E 1 x *
      Real.exp (t * (loaded E W N x - loaded E S N x))) * Real.exp (1/(i:ℝ)) := by
  let Z := fun x => Real.exp (t * (loaded E W N x - loaded E S N x))
  let d := fun x => loaded E (insert i W) N x - loaded E W N x
  have hZ : readsOnly (obs E) W Z := by
    intro x y hxy
    unfold Z
    rw [loaded_reads E W N x y hxy, loaded_reads E S N x y (fun k hk => hxy k (hs hk))]
  calc
    _ ≤ ∑ x ∈ worlds E, (density E 1 x * Z x * Real.exp (1/(i:ℝ)) +
          density E 1 x * Z x * d x * t) := by
      refine sum_le_sum fun x _ => ?_
      have heq : Real.exp (t * (loaded E (insert i W) N x - loaded E S N x)) =
          Z x * Real.exp (t*d x) := by
        unfold Z
        rw [← Real.exp_add]
        unfold d
        congr 1
        ring
      rw [heq, ← mul_assoc]
      have ha : 0 ≤ density E 1 x * Z x :=
        mul_nonneg (density_nonneg le_rfl hE x) (Real.exp_pos _).le
      refine (mul_le_mul_of_nonneg_left
        (exp_increment (hE i hi) (loaded_bound hE hi hf hN x) ht) ha).trans_eq ?_
      unfold d
      ring
    _ = _ := by
      unfold d
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, loaded_centered hE hi hf N hZ,
        zero_mul, add_zero]

theorem loaded_exp (hE : ∀ k ∈ E, 1 < (k:ℝ))
    (hN : ∀ k ∈ E \ S, (k:ℝ) ≤ N)
    (ht : ∀ k ∈ E \ S, (2 * N * t) ^ 2 ≤ (k:ℝ)) (hW : W ⊆ E \ S) :
    (∑ x ∈ worlds E, density E 1 x *
      Real.exp (t * (loaded E (W ∪ S) N x - loaded E S N x))) ≤
    Real.exp (∑ k ∈ W, 1/(k:ℝ)) := by
  induction W using Finset.induction_on with
  | empty => simp [density_total le_rfl hE]
  | @insert i U hu ih =>
    have hi := hW (mem_insert_self i U)
    have hU : U ⊆ E \ S := (subset_insert i U).trans hW
    have hi' := mem_sdiff.mp hi
    rw [insert_union, sum_insert hu, add_comm, Real.exp_add]
    exact (loaded_exp_step hE hi'.1 (by simp [hu, hi'.2] : i ∉ U ∪ S)
      (hN i hi) (ht i hi) subset_union_right).trans
      (mul_le_mul_of_nonneg_right (ih hU) (Real.exp_pos _).le)

theorem loaded_deviation (hE : ∀ k ∈ E, 1 < (k:ℝ)) (hs : S ⊆ E)
    (hN : ∀ k ∈ E \ S, (k:ℝ) ≤ N)
    (ht : ∀ k ∈ E \ S, (2 * N * t) ^ 2 ≤ (k:ℝ)) (ht0 : 0 ≤ t) (u : ℝ) :
    (∑ x ∈ worlds E, if u < |loaded E E N x - loaded E S N x|
      then density E 1 x else 0) ≤
      2 * Real.exp ((∑ k ∈ E \ S, 1/(k:ℝ)) - t * u) := by
  let d := fun x => loaded E E N x - loaded E S N x
  have hneg : ∀ k ∈ E \ S, (2 * N * (-t)) ^ 2 ≤ (k:ℝ) := by
    simpa only [mul_neg, neg_sq] using ht
  have hp := loaded_exp hE hN ht (Subset.refl _)
  have hm := loaded_exp hE hN hneg (Subset.refl _)
  rw [sdiff_union_of_subset hs] at hp hm
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), sum_mul]
  calc
    _ ≤ ∑ x ∈ worlds E, (density E 1 x * Real.exp (t*d x) +
        density E 1 x * Real.exp ((-t)*d x)) := by
      refine sum_le_sum fun x _ => ?_
      have hx := density_nonneg le_rfl hE x
      split
      next h =>
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hx
        rcases le_total 0 (d x) with hdx | hdx
        · change u < |d x| at h
          rw [abs_of_nonneg hdx] at h
          exact le_add_of_le_of_nonneg
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le ht0)) (Real.exp_pos _).le
        · change u < |d x| at h
          rw [abs_of_nonpos hdx] at h
          rw [neg_mul, ← mul_neg]
          exact le_add_of_nonneg_of_le (Real.exp_pos _).le
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le ht0))
      next => rw [zero_mul]; positivity
    _ ≤ _ := by
      rw [sum_add_distrib, two_mul]
      exact add_le_add hp hm

theorem uniform_event (E : Finset ℕ) (D : (ℕ → ℕ) → Prop) :
    ((draws E).filter fun a => D (extend E a)).card / modulusProd E =
      ∑ x ∈ worlds E, if D (reps E x) then density E 1 x else 0 := by
  have hev (a) : eventMass E (sampleRate 1) (fun _ => D a) = if D a then 1 else 0 := by
    by_cases h : D a <;> simp [h, eventMass, mass_total]
  have he := average_event E 1 (fun a _ => D a)
  simp_rw [hev] at he
  rw [natCast_card_filter]
  exact he

end NullModel

end PrimeCover.Sampling
