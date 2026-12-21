module

public import PrimeCover.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # A list of possible rational alignments

A full box has independent bins. To charge a list of candidates we need one
bin's total alignment weight plus its pairwise collisions. The bin itself
may have arbitrary nonnegative weights. -/
noncomputable section
open Finset
namespace PrimeCover.Owners
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- A point aligned to m candidates incurs m charges. One is paid for by
the point, and the rest can be charged to ordered pairs of distinct candidates. -/
private theorem charge (C : Finset α) (A : α → Finset β) (p : β) (r : ℝ) (hr : 0 ≤ r) :
    (∑ i ∈ C, if p ∈ A i then r else 0) ≤
      r + ∑ i ∈ C, ∑ j ∈ C.erase i, if p ∈ A i ∧ p ∈ A j then r else 0 := by
  by_cases h : ∃ i ∈ C, p ∈ A i
  · obtain ⟨i, hi, hp⟩ := h
    have hnonneg (t : α) (_ : t ∈ C) :
        0 ≤ ∑ j ∈ C.erase t, if p ∈ A t ∧ p ∈ A j then r else 0 :=
      sum_nonneg (by intro j _; split <;> simp [hr])
    have hrow := single_le_sum hnonneg hi
    rw [← sum_erase_add _ _ hi, ite_eq_left hp, add_comm]
    apply add_le_add le_rfl
    simpa only [hp, true_and] using hrow
  · push Not at h
    have he : (∑ i ∈ C, if p ∈ A i then r else 0) = 0 :=
      sum_eq_zero (fun i hi => ite_eq_right (h i hi))
    rw [he]
    exact add_nonneg hr (sum_nonneg fun i _ =>
      sum_nonneg fun j _ => by split <;> simp [hr])

/-- Distinct candidates share at most δ of the mass in the chosen bin. -/
theorem total_alignment_le (C : Finset α) (E : Finset β) (A : α → Finset β)
    (μ : β → ℝ) (hμ : ∀ p ∈ E, 0 ≤ μ p) (ht : ∑ p ∈ E, μ p = 1)
    (δ : ℝ) (hδ : ∀ i ∈ C, ∀ j ∈ C, j ≠ i →
      (∑ p ∈ E, if p ∈ A i ∧ p ∈ A j then μ p else 0) ≤ δ) :
    (∑ i ∈ C, ∑ p ∈ E, if p ∈ A i then μ p else 0)
      ≤ 1 + C.card * ((C.card - 1 : ℕ) : ℝ) * δ := by
  rw [sum_comm]
  refine (sum_le_sum (s := E) fun p hp => charge C A p (μ p) (hμ p hp)).trans ?_
  rw [sum_add_distrib, ht, sum_comm]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _i ∈ C, ∑ _j ∈ range (C.card - 1), δ := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      have h1 := sum_le_sum (s := C.erase i)
        (fun j hj => hδ i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
      simpa only [sum_const, card_erase_of_mem hi, card_range] using h1
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, mul_assoc]

omit [DecidableEq α] in
/-- Use the sum bound in one bin and geometric decay in all other bins. -/
theorem product_list_le (C : Finset α) (J : Finset γ) (j₀ : γ) (h₀ : j₀ ∈ J)
    (a : α → γ → ℝ) (ha : ∀ i ∈ C, ∀ j ∈ J, 0 ≤ a i j)
    (q M : ℝ) (hq : 0 ≤ q) (hM : ∑ i ∈ C, a i j₀ ≤ M)
    (h : ∀ i ∈ C, ∀ j ∈ J, j ≠ j₀ → a i j ≤ q) :
    (∑ i ∈ C, ∏ j ∈ J, a i j) ≤ M * q ^ (J.card - 1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (pow_nonneg hq (J.card - 1)))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_prod_erase J (a i) h₀]
  apply mul_le_mul_of_nonneg_left _ (ha i hi j₀ h₀)
  have hx : (∏ j ∈ J.erase j₀, a i j) ≤ ∏ _j ∈ J.erase j₀, q :=
    prod_le_prod₀ (fun j hj => ha i hi j (mem_erase.mp hj).2)
      (fun j hj => h i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
  simpa only [prod_const, card_erase_of_mem h₀] using hx

end PrimeCover.Owners
