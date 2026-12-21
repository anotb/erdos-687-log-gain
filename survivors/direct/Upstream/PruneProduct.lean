/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.FrozenBoxes
public import Upstream.PruneMass
public import OAI.NumberTheory.Jacobsthal.Partitions.TwoSingletonBins

@[expose] public section

/-! # Two independent tests inside an OpenAI word box

After freezing the multiplicities, a singleton bin is one independent
prime variable under the reciprocal product measure. Two such variables
give a product majorant for any condition that implies both alignments.
-/

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosInverseAlignment ErdosCofactorChoices ErdosSubsetWord FiniteBoxWordMass
open CanonicalSubsetBox TwoSingletonBins SingletonBinSelection
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Boxes

local notation "binMass" => PrimeBinAlignmentMass.mass
variable {n : ℕ} (P : Fin n → Finset ℕ) (m : Fin n → ℕ)

private theorem filtered_sum (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (A : Word → Prop) :
    volume ((wordBox P m).filter A) =
      ∑ f ∈ selections P m, (selectionProduct f : ℝ)⁻¹ *
        (if A (descendingWord f) then 1 else 0) := by
  rw [volume, sum_filter, wordBox, sum_image]
  · apply sum_congr rfl
    intro f hf
    rw [weight, descendingWord_product P hd f
      (fun i => ((mem_selections P m f).mp hf i).1), one_div, mul_ite, mul_one, mul_zero]
  · intro f hf g hg he
    exact word_injective P hd f g (fun i => ((mem_selections P m f).mp hf i).1)
      (fun i => ((mem_selections P m g).mp hg i).1) he

private theorem mass_product (s t : Finset ℕ) :
    binMass s * binMass t * selectionMass P m =
    ∑ p ∈ s, ∑ u ∈ t, ∑ f ∈ selections P m,
      (p:ℝ)⁻¹ * (u:ℝ)⁻¹ * (selectionProduct f:ℝ)⁻¹ := by
  unfold PrimeBinAlignmentMass.mass selectionMass
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum (s := t), sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]

private theorem volume_two (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (i j : Fin n) (hij : i ≠ j) (hi : m i = 1) (hj : m j = 1) :
    volume (wordBox P m) =
      binMass (P i) * binMass (P j) * selectionMass P (eraseTwo m i j) := by
  rw [volume_eq, ← source_mass, wordBox_mass _ _ hd]
  have h := two_singleton_weighted_sum P m i j hij hi hj (fun _ => 1)
  simp only [mul_one] at h
  refine h.trans ?_
  exact (mass_product P _ _ _).symm

theorem two_share_bound (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (i j : Fin n) (hij : i ≠ j) (hi : m i = 1) (hj : m j = 1)
    (hMi : 0 < binMass (P i)) (hMj : 0 < binMass (P j))
    (a : ℕ → ℤ) (q : ℚ) (A : Word → Prop)
    (hA : ∀ ps, A ps → ∀ p ∈ ps, p ∈ P i ∨ p ∈ P j → aligns a q p) :
    volume ((wordBox P m).filter A) ≤
      share (P i) a q * share (P j) a q * volume (wordBox P m) := by
  rw [filtered_sum P m hd A, two_singleton_weighted_sum P m i j hij hi hj
    (fun f => if A (descendingWord f) then 1 else 0), volume_two P m hd i j hij hi hj]
  calc
    _ ≤ binMass ((P i).filter (aligns a q)) * binMass ((P j).filter (aligns a q)) *
        selectionMass P (eraseTwo m i j) := by
      rw [mass_product, sum_filter]
      apply sum_le_sum
      intro p hp
      by_cases hpa : aligns a q p
      · rw [ite_eq_left hpa, sum_filter]
        apply sum_le_sum
        intro u hu
        by_cases hua : aligns a q u
        · rw [ite_eq_left hua]
          apply sum_le_sum
          intro f _
          split
          · simp
          · simp only [mul_zero]
            positivity
        · rw [ite_eq_right hua]
          apply sum_nonpos
          intro f _
          have hnu : ¬ A (descendingWord (fillTwo f i j p u)) := by
            intro h
            exact hua (hA _ h u ((mem_descendingWord _ _).mpr
              ⟨j, by simp [fillTwo, fillSelection, Ne.symm hij]⟩) (Or.inr hu))
          simp [hnu]
      · rw [ite_eq_right hpa]
        apply sum_nonpos
        intro u _
        apply sum_nonpos
        intro f _
        have hnp : ¬ A (descendingWord (fillTwo f i j p u)) := by
          intro h
          exact hpa (hA _ h p ((mem_descendingWord _ _).mpr
            ⟨i, by simp [fillTwo, fillSelection]⟩) (Or.inl hp))
        simp [hnp]
    _ = _ := by
      unfold share
      field_simp

end PrimeCover.SieveTree.Frozen.Source
