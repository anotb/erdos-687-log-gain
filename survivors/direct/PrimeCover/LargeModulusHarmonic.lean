/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusHard

@[expose] public section

/-! # Harmonic measure in an isolated-prime rectangle -/
noncomputable section
open Finset
namespace PrimeCover.LargeModulus
open SieveTree SieveTree.Frozen SieveTree.Boxes
open scoped Classical

def weighted (P Q : Finset ℕ) (E : ℕ → ℕ → Prop) : ℝ :=
  ∑ q ∈ Q, (1 / (q : ℝ)) * ∑ p ∈ P, if E p q then 1 / (p : ℝ) else 0

variable {P Q : Finset ℕ} {U : Box} {word : ℕ → ℕ → Word} {K : ℕ} {z ξ R δ : ℝ}
  {E F G : ℕ → ℕ → Prop}

theorem weighted_volume (h : Rectangle z ξ K U P Q word) (D : Word → Prop) [DecidablePred D] :
    volume (U.filter D) = weighted P Q (fun p q => D (word p q)) := by
  rw [h.eq, volume, productWords, sum_filter, sum_image h.inj, sum_product, sum_comm, weighted]
  refine sum_congr rfl fun q hq => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [weight, h.prod p hp q hq, Nat.cast_mul, mul_ite, mul_zero]
  simp [mul_comm]

theorem rectangle_volume (h : Rectangle z ξ K U P Q word) :
    volume U = ∑ q ∈ Q, 1 / (q : ℝ) * ∑ p ∈ P, 1 / (p : ℝ) := by
  simpa only [filter_true, weighted, ite_true] using weighted_volume h (fun _ => True)

theorem weighted_mono (h : ∀ p ∈ P, ∀ q ∈ Q, E p q → F p q) :
    weighted P Q E ≤ weighted P Q F := by
  refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by positivity)
  by_cases he : E p q
  · simp only [ite_eq_left he, ite_eq_left (h p hp q hq he), le_refl]
  · rw [ite_eq_right he]
    split <;> positivity

theorem weighted_union (h : ∀ p ∈ P, ∀ q ∈ Q, E p q → F p q ∨ G p q) :
    weighted P Q E ≤ weighted P Q F + weighted P Q G := by
  unfold weighted
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by positivity)
  by_cases he : E p q
  · rw [ite_eq_left he]
    rcases h p hp q hq he with hf | hg
    · rw [ite_eq_left hf]; exact le_add_of_nonneg_right (by split <;> positivity)
    · rw [ite_eq_left hg]; exact le_add_of_nonneg_left (by split <;> positivity)
  · rw [ite_eq_right he]
    split_ifs <;> positivity

theorem weighted_cover {ι : Type} (I : Finset ι) (A : ι → ℕ → ℕ → Prop)
    (h : ∀ p ∈ P, ∀ q ∈ Q, E p q → ∃ i ∈ I, A i p q) :
    weighted P Q E ≤ ∑ i ∈ I, weighted P Q (A i) := by
  unfold weighted
  rw [sum_comm (s := I)]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_sum, sum_comm (s := I)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by positivity)
  by_cases he : E p q
  · obtain ⟨i,hi,ha⟩ := h p hp q hq he
    refine le_trans ?_ (single_le_sum (f := fun i => if A i p q then 1 / (p : ℝ) else 0)
      (fun _ _ => by split <;> positivity) hi)
    rw [ite_eq_left he, ite_eq_left ha]
  · rw [ite_eq_right he]
    exact sum_nonneg fun _ _ => by split <;> positivity

theorem weighted_count (h : Rectangle z ξ K U P Q word) (hR : 0 < R) (hδ : 0 ≤ δ)
    (hP : ∀ p ∈ P, R < (p : ℝ) ∧ (p : ℝ) ≤ 2 * R)
    (hcnt : ∀ q ∈ Q, ((P.filter fun p => E p q).card : ℝ) / P.card ≤ δ) :
    weighted P Q E ≤ 2 * δ * volume U := by
  rw [rectangle_volume h, mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [mul_left_comm (2 * δ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sum_filter]
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr h.P_nonempty)
  have hc := (div_le_iff₀ hn).mp (hcnt q hq)
  calc
    _ ≤ ∑ _ ∈ P.filter (fun p => E p q), 1 / R := sum_le_sum fun p hp =>
      one_div_le_one_div_of_le hR (hP p (mem_filter.mp hp).1).1.le
    _ ≤ δ * P.card * (1 / R) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 2 * δ * ∑ _ ∈ P, 1 / (2 * R) := by rw [sum_const,nsmul_eq_mul]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun p hp =>
      one_div_le_one_div_of_le (hR.trans (hP p hp).1) (hP p hp).2) (by positivity)

end PrimeCover.LargeModulus
