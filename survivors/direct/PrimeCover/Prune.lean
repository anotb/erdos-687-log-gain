/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.BoxCut

@[expose] public section

/-! # Pruning a list using two independent search bins

Keep candidates popular in one bin. The second bin controls the sum of
the masses discarded. Thus the size of the surviving list depends only
on the prescribed tolerance, even if the input list grows. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeCover.SieveTree.Boxes

theorem prune {V : Type} [DecidableEq V] (U : Box) (L : Finset V) (A : V → Word → Prop)
    (p q : V → ℝ) {θ : ℝ} (ht : 0 < θ)
    (hp : ∀ v ∈ L, 0 ≤ p v) (hq : ∀ v ∈ L, 0 ≤ q v)
    (hp' : ∑ v ∈ L, p v ≤ 2) (hq' : ∑ v ∈ L, q v ≤ 2)
    (h : ∀ v ∈ L, volume (U.filter (A v)) ≤ p v * q v * volume U) :
    ∃ S ⊆ L, S.card ≤ ⌈4 / θ⌉₊ ∧
      volume (U.filter fun ps => ∃ v ∈ L \ S, A v ps) ≤ θ * volume U := by
  let S := L.filter fun v => θ / 2 ≤ p v
  have hs : S ⊆ L := filter_subset _ _
  refine ⟨S, hs, ?_, ?_⟩
  · have hm : (S.card : ℝ) * (θ / 2) ≤ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum (fun i hi => (mem_filter.mp hi).2)).trans
        ((sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => hp i hi)).trans hp')
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (show (S.card : ℝ) ≤ 4 / θ from (le_div_iff₀ ht).mpr (by linarith)).trans
      (Nat.le_ceil _)
  · let W := fun v => U.filter (A v)
    have hh : (U.filter fun ps => ∃ v ∈ L \ S, A v ps) ⊆ (L \ S).biUnion W := by
      intro ps hps
      obtain ⟨hU, v, hv, ha⟩ := mem_filter.mp hps
      exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hU, ha⟩⟩
    refine (mono hh).trans ((union_bound _ _).trans ?_)
    have hsum : ∑ v ∈ L \ S, q v ≤ 2 :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i hi _ => hq i hi)).trans hq'
    calc
      _ ≤ ∑ v ∈ L \ S, θ / 2 * q v * volume U := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨hl, hn⟩ := mem_sdiff.mp hv
        have hv' : p v ≤ θ / 2 :=
          le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hl, h⟩))
        exact (h v hl).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hv' (hq v hl)) (volume_nonneg U))
      _ ≤ _ := by
        rw [← sum_mul, ← mul_sum]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (volume_nonneg U)

end PrimeCover.SieveTree.Boxes
