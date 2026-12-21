/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.InverseRefine

@[expose] public section

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosCofactorChoices ErdosInverseCells ErdosInverseBoxHeight ErdosInversePrimeBin
open LogarithmicBinScale LogarithmicBinPartition
open ErdosInverseAlignment ErdosInverseStructured
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Boxes LargeModulus
open ErdosPrimitiveIntercept
variable {K F p q : ℕ} {a z ξ α C c ε : ℝ} {f : ℕ → ℕ} {U : Box}
  {W : Window K a z ξ α f U}


theorem weighted_pairs (P D : Finset ℕ) (E : ℕ → ℕ → Prop) :
    weighted P D E = ∑ x ∈ (P ×ˢ D).filter (fun x => E x.1 x.2),
      (1/(x.2:ℝ)) * (1/(x.1:ℝ)) := by
  rw [weighted,sum_filter,sum_product,sum_comm]
  simp only [mul_sum, mul_ite, mul_zero]

theorem cell_fraction {P D : Finset ℕ} {R : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hP : ∀ p ∈ P, R < (p:ℝ) ∧ (p:ℝ) ≤ 2*R)
    (hD : ∀ q ∈ D, 0 < (q:ℝ)) (hd : ∀ q ∈ D, ∀ r ∈ D, (q:ℝ) ≤ 2*r)
    (E : ℕ → ℕ → Prop)
    (hcnt : (((P ×ˢ D).filter fun x => E x.1 x.2).card:ℝ) ≤ 8*c*P.card*D.card) :
    weighted P D E ≤ 32*c*∑ q ∈ D, 1/(q:ℝ) * ∑ p ∈ P, 1/(p:ℝ) := by
  by_cases he : D.Nonempty
  · obtain ⟨q,hq,hm⟩ := exists_min_image D (fun r => (r:ℝ)) he
    have h := hD q hq
    let A := (P ×ˢ D).filter fun x => E x.1 x.2
    rw [weighted_pairs]
    calc
      _ ≤ ∑ _ ∈ A, 1/(q:ℝ)*(1/R) := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hx).1
        exact mul_le_mul (one_div_le_one_div_of_le h (hm _ h₂))
          (one_div_le_one_div_of_le hR (hP _ h₁).1.le) (by positivity) (by positivity)
      _ ≤ (8*c*P.card*D.card)*(1/(q:ℝ)*(1/R)) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = 32*c*∑ _ ∈ D, 1/(2*(q:ℝ))*∑ _ ∈ P, 1/(2*R) := by
        rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
        field_simp
        ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => ?_) (by positivity)
        exact mul_le_mul (one_div_le_one_div_of_le (hD _ hr) (hd _ hr q hq))
          (sum_le_sum fun p hp => one_div_le_one_div_of_le (hR.trans (hP p hp).1) (hP p hp).2)
          (sum_nonneg fun _ _ => by positivity) (by positivity)
  rw [not_nonempty_iff_eq_empty.mp he]
  simp [weighted]

/-- Discard cells of size less than V/Z. The input t bounds all three
losses, from the number of labels, the cofactor count, and the range of q. -/
theorem discard_weight {ι : Type} [Fintype ι] {Q : Finset ℕ}
    (label : ℕ → ι) (V Z t δ b : ℝ)
    (hV : 0 < V) (hZ : 0 < Z) (ht : 0 < t) (hδ : 0 < δ) (hb : 0 ≤ b)
    (hnum : (Fintype.card ι:ℝ) ≤ t) (hn : V/t ≤ Q.card)
    (hq : ∀ q ∈ Q, 0 < (q:ℝ) ∧ (q:ℝ) ≤ V ∧ V/(q:ℝ) ≤ t)
    (hscale : 2*t^3 ≤ δ*Z) :
    (∑ q ∈ discardedPoints Q label (V/Z), 1/(q:ℝ)*b) ≤
      δ/2 * ∑ q ∈ Q, 1/(q:ℝ)*b := by
  let X := discardedPoints Q label (V/Z)
  have hX : (X.card:ℝ) ≤ t*(V/Z) :=
    (discardedPoints_card_bound Q label _ (by positivity : 0 ≤ V/Z)).trans
      (mul_le_mul_of_nonneg_right hnum (by positivity))
  calc
    _ ≤ ∑ _ ∈ X, t/V*b := by
      refine sum_le_sum fun q h => mul_le_mul_of_nonneg_right ?_ hb
      obtain ⟨h₁,_,h₂⟩ := hq q (discardedPoints_subset Q label _ h)
      rw [div_le_iff₀ h₁] at h₂
      rw [div_le_div_iff₀ h₁ hV]
      simpa only [one_mul] using h₂
    _ ≤ t*(V/Z)*(t/V*b) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hX (by positivity)
    _ ≤ δ/2*((V/t)*(1/V*b)) := by
      rw [show t*(V/Z)*(t/V*b) = (t^2/Z)*b by field_simp,
        show δ/2*((V/t)*(1/V*b)) = (δ/(2*t))*b by field_simp]
      apply mul_le_mul_of_nonneg_right _ hb
      rw [div_le_div_iff₀ hZ (by positivity)]
      linarith
    _ ≤ δ/2*∑ _ ∈ Q, 1/V*b := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun q h =>
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (hq q h).1 (hq q h).2.1) hb)
      (by positivity)

end PrimeCover.SieveTree.Frozen.Source
