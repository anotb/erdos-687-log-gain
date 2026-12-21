/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.InverseLines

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


def badPairs (W : Window K a z ξ α f U) (c ε : ℝ) (j : TestIndex K) (S : Finset ℕ)
    (p q : ℕ) := W.marked ε j S p q ∧ ¬ ∃ r ∈ candidates W c, W.captures r p q

def rowsOf (P : Finset ℕ) (A : Finset (ℕ × ℕ)) (q : ℕ) : Finset ℕ :=
  P.filter (fun p => (p,q) ∈ A)

theorem sum_rowsOf (P D : Finset ℕ) (A : Finset (ℕ × ℕ)) (hA : A ⊆ P ×ˢ D) :
    (A.card:ℝ) = ∑ q ∈ D, ((rowsOf P A q).card:ℝ) := by
  have hu := sum_boole (s := P ×ˢ D) (R := ℝ) (p := fun x => x ∈ A)
  rw [filter_mem_eq_inter,inter_eq_right.mpr hA,sum_product,sum_comm] at hu
  exact hu.symm.trans (sum_congr rfl fun q _ => sum_boole _ _)

theorem many_rows (hc : 0 < c) {P D : Finset ℕ} {A : Finset (ℕ × ℕ)}
    (hA : A ⊆ P ×ˢ D)
    (hrare : ((D.filter fun q => c*(P.card:ℝ) ≤ ((rowsOf P A q).card:ℝ)).card:ℝ)
      ≤ c*D.card) :
    (A.card:ℝ) ≤ 2*c*P.card*D.card := by
  rw [sum_rowsOf P D A hA]
  calc
    _ ≤ ∑ q ∈ D, (c*P.card + (if c*(P.card:ℝ) ≤ ((rowsOf P A q).card:ℝ)
          then (P.card:ℝ) else 0)) := by
      refine sum_le_sum fun q hq => ?_
      split
      · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (le_add_of_nonneg_left (by positivity))
      · linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hrare (Nat.cast_nonneg (α := ℝ) P.card)]

theorem count_labels {M : ℕ} (hM : 0 < M) (hm : (M:ℝ) ≤ sourceZ z)
    {H : Finset ℕ} {V : ℝ} (hV : 0 ≤ V)
    (h : ∀ D ⊆ H, ∀ q ∈ D, (∀ r ∈ D, r ≡ q [MOD M] ∧ rep f r ≡ rep f q [MOD M]) →
      (D.card:ℝ) ≤ V/(sourceZ z)^4) :
    (H.card:ℝ) ≤ V/(sourceZ z)^2 := by
  let L : ℕ → Fin M × Fin M := fun q =>
    (⟨q%M,Nat.mod_lt q hM⟩,⟨rep f q%M,Nat.mod_lt _ hM⟩)
  have hZ : 0 < sourceZ z := Real.exp_pos _
  have hf (i : Fin M × Fin M) : ((labelFiber H L i).card:ℝ) ≤ V/(sourceZ z)^4 := by
    by_cases he : (labelFiber H L i).Nonempty
    · obtain ⟨q,hq⟩ := he
      apply h _ (labelFiber_subset _ _ _) q hq
      intro r hr
      have hs : L r = L q := ((mem_labelFiber H L i r).mp hr).2.trans
        ((mem_labelFiber H L i q).mp hq).2.symm
      exact ⟨congrArg (fun x : Fin M × Fin M => x.1.val) hs,congrArg (fun x : Fin M × Fin M => x.2.val) hs⟩
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    positivity
  have hp := sum_label_fibers H L (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hp
  rw [← hp]
  calc
    _ ≤ ∑ _ : Fin M × Fin M, V/(sourceZ z)^4 := sum_le_sum fun i _ => hf i
    _ = (M:ℝ)^2 * (V/(sourceZ z)^4) := by simp [sq]
    _ ≤ (sourceZ z)^2 * (V/(sourceZ z)^4) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm _) (by positivity)
    _ = _ := by field_simp

set_option maxHeartbeats 900000 in
theorem count_at_cell (h : scarce W F c) (hs : W.SampleSlopes F ε)
    (hc : 0 < c) (hZc : 1 ≤ c * sourceZ z) (hV : 0 ≤ W.V)
    (j : TestIndex K) (S D : Finset ℕ) (hD : D ⊆ W.Q) (hsize : W.V/sourceZ z ≤ (D.card:ℝ))
    (hfix : ∀ q ∈ D, ∀ r ∈ D, W.lo q = W.lo r ∧ W.hi q = W.hi r) :
    (((W.P ×ˢ D).filter fun x => badPairs W c ε j S x.1 x.2).card:ℝ)
      ≤ 8*c*W.P.card*D.card := by
  let A := (W.P ×ˢ D).filter fun x => badPairs W c ε j S x.1 x.2
  change (A.card:ℝ) ≤ _
  by_cases ha : A.Nonempty
  · have hh (x : ℕ × ℕ) (hx : x ∈ A) : x.1 ∈ W.P ∧ x.2 ∈ D ∧ badPairs W c ε j S x.1 x.2 :=
      ⟨(mem_product.mp (mem_filter.mp hx).1).1,(mem_product.mp (mem_filter.mp hx).1).2,
        (mem_filter.mp hx).2⟩
    obtain ⟨M,hM,hm,Y,hY,hcard,hsl⟩ := hs j S A ha
      (fun x hx => ⟨(hh x hx).1,hD (hh x hx).2.1,(hh x hx).2.2.1⟩)
      (fun x hx y hy => by
        obtain ⟨he,he'⟩ := hfix _ (hh _ hx).2.1 _ (hh _ hy).2.1
        simp only [Window.familyAt, Window.node, Window.spanAt, he, he', and_self])
    let H := D.filter fun q => c*(W.P.card:ℝ) ≤ ((rowsOf W.P Y q).card:ℝ)
    have hHD : H ⊆ D := filter_subset _ _
    have hH : (H.card:ℝ) ≤ W.V/(sourceZ z)^2 := by
      apply count_labels (f:=f) hM hm hV
      intro L hL q hq hsame
      obtain ⟨T,hT,ht⟩ := hsl q (hD (hHD (hL hq)))
      apply h T hT L ((hL.trans hHD).trans hD)
      intro r hr
      apply le_trans (mem_filter.mp (hL hr)).2
      apply Nat.cast_le.mpr (card_le_card ?_)
      intro p hp
      obtain ⟨hp,hpr⟩ := mem_filter.mp hp
      obtain ⟨s,hs,he⟩ := ht (p,r) hpr (hsame r hr).1 (hsame r hr).2
      refine mem_filter.mpr ⟨hp,⟨s,hs,?_⟩,?_⟩
      · simpa only [rowPoint, Int.cast_natCast] using he
      · simpa only [rowPoint, Int.toNat_natCast] using bad_candidate (hh (p,r) (hY hpr)).2.2.2
    have hz : 0 < sourceZ z := Real.exp_pos _
    have hh' : (H.card:ℝ) ≤ c*D.card := calc
      _ ≤ W.V/(sourceZ z)^2 := hH
      _ ≤ c*(W.V/sourceZ z) := by
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_left hZc hV]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize hc.le
    have hy := many_rows hc (hY.trans (filter_subset _ _)) hh'
    have ha' : (A.card:ℝ) ≤ 4*Y.card := by exact_mod_cast hcard
    linarith
  rw [not_nonempty_iff_eq_empty.mp ha,card_empty,Nat.cast_zero]
  positivity

end PrimeCover.SieveTree.Frozen.Source
