/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.BoxCut
public import PrimeCover.Owners

@[expose] public section

/-! # Controlling the whole list when identifying the tag

The first search coordinate pays for the entire list. An owner need not
belong to that list, so disagreement with such an owner is charged
separately. All masses refer to the entire box before restricting to
particular entries or testing their counts.
-/
noncomputable section
open Finset
open scoped Classical
namespace PrimeCover.SieveTree.Boxes
abbrev Candidate := ℤ × ℕ

structure Search (U : Box) (L : Finset Candidate) where
  J : Finset ℕ
  inhabited : J.Nonempty
  owner : ℕ → Option Candidate
  align : Candidate → ℕ → Box
  fraction : Candidate → ℕ → ℝ
  q : ℝ
  δ : ℝ
  pos : 0 < volume U
  nonneg : 0 ≤ q
  decay : q < 1
  err : 0 ≤ δ
  fraction_nonneg : ∀ v ∈ L, ∀ j ∈ J, 0 ≤ fraction v j
  marginal : ∀ v ∈ L, ∀ j ∈ J, fraction v j * volume U = volume (U ∩ align v j)
  independent : ∀ v ∈ L,
    volume (U.filter fun ps => ∀ j ∈ J, ps ∈ align v j) ≤ (∏ j ∈ J, fraction v j) * volume U
  not_owner : ∀ v ∈ L, ∀ j ∈ J, owner j ≠ some v → fraction v j ≤ q
  collision : ∀ v ∈ L, ∀ j ∈ J, ∀ u, u ∈ L ∨ owner j = some u → u ≠ v →
    volume (U ∩ (align v j ∩ align u j)) ≤ δ * volume U

namespace Search
variable {U : Box} {L : Finset Candidate} (s : Search U L)

def unowned : Finset Candidate := L.filter fun v => ∀ j ∈ s.J, s.owner j ≠ some v

def identified (v : Candidate) (ps : Word) : Prop :=
  (∃ j ∈ s.J, s.owner j = some v) ∧
    ∀ j ∈ s.J, ∀ u, s.owner j = some u → ps ∈ s.align u j → u = v

def allAligned (v : Candidate) : Box := U.filter fun ps => ∀ j ∈ s.J, ps ∈ s.align v j

def conflict (v : Candidate) (j : ℕ) : Box :=
  U.filter fun ps => ps ∈ s.align v j ∧
    ∃ u, s.owner j = some u ∧ u ≠ v ∧ ps ∈ s.align u j

def unidentified : Box :=
  U.filter fun ps => ∃ v ∈ L, (∀ j ∈ s.J, ps ∈ s.align v j) ∧ ¬ s.identified v ps

theorem fraction_sum {j : ℕ} (hj : j ∈ s.J) :
    ∑ v ∈ s.unowned, s.fraction v j ≤
      1 + L.card * ((L.card - 1 : ℕ) : ℝ) * s.δ := by
  let μ := fun ps => weight ps / volume U
  have hp := s.pos
  have hμ : ∀ ps ∈ U, 0 ≤ μ ps := fun ps _ => div_nonneg (weight_nonneg ps) hp.le
  have hm : ∑ ps ∈ U, μ ps = 1 := by
    unfold μ
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self hp.ne'
  have hsub : s.unowned ⊆ L := filter_subset _ _
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun v hv _ => s.fraction_nonneg v hv j hj)) ?_
  have he (v) (hv : v ∈ L) :
      s.fraction v j = ∑ ps ∈ U, if ps ∈ s.align v j then μ ps else 0 := by
    rw [← sum_filter, filter_mem_eq_inter]
    unfold μ
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, eq_div_iff hp.ne']
    exact s.marginal v hv j hj
  rw [sum_congr rfl he]
  refine Owners.total_alignment_le L U (fun v => s.align v j) μ hμ hm s.δ ?_
  intro v hv u hu hn
  simp only [← mem_inter, ← sum_filter, filter_mem_eq_inter]
  unfold μ
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ hp]
  exact s.collision v hv j hj u (.inl hu) hn

theorem unowned_bound :
    volume (s.unowned.biUnion s.allAligned) ≤
      (1 + L.card * ((L.card - 1 : ℕ) : ℝ) * s.δ) * s.q ^ (s.J.card - 1) * volume U := by
  obtain ⟨j, hj⟩ := s.inhabited
  refine (union_bound _ _).trans ?_
  refine le_trans (sum_le_sum (fun v hv =>
    s.independent v (mem_filter.mp hv).1)) ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ s.pos.le
  exact Owners.product_list_le _ _ j hj s.fraction
    (fun v hv => s.fraction_nonneg v (mem_filter.mp hv).1)
    _ _ s.nonneg (s.fraction_sum hj)
    (fun v hv k hk _ => s.not_owner v (mem_filter.mp hv).1 k hk ((mem_filter.mp hv).2 k hk))

theorem conflict_bound {v : Candidate} (hv : v ∈ L) {j : ℕ} (hj : j ∈ s.J) :
    volume (s.conflict v j) ≤ s.δ * volume U := by
  by_cases h : ∃ u, s.owner j = some u ∧ u ≠ v
  · obtain ⟨u, he, hn⟩ := h
    refine le_trans (mono ?_) (s.collision v hv j hj u (.inr he) hn)
    intro ps hp
    obtain ⟨hm, h1, x, hx, _, h2⟩ := mem_filter.mp hp
    have : x = u := Option.some.inj (hx.symm.trans he)
    exact mem_inter.mpr ⟨hm, mem_inter.mpr ⟨h1, this ▸ h2⟩⟩
  · have hempty : s.conflict v j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ps hp
      obtain ⟨_, _, u, hu, hn, _⟩ := mem_filter.mp hp
      exact h ⟨u, hu, hn⟩
    rw [hempty, volume, sum_empty]
    exact mul_nonneg s.err s.pos.le

theorem misidentified_bound :
    volume (L.biUnion fun v => s.J.biUnion (s.conflict v)) ≤
      (L.card * (s.J.card : ℝ) * s.δ) * volume U := by
  refine (union_bound _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ L, ∑ _j ∈ s.J, s.δ * volume U :=
      sum_le_sum fun _ hv => (union_bound _ _).trans
        (sum_le_sum fun _ hj => s.conflict_bound hv hj)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

def loss : ℝ := (1 + L.card * ((L.card - 1 : ℕ) : ℝ) * s.δ) * s.q ^ (s.J.card - 1) +
  L.card * (s.J.card : ℝ) * s.δ

theorem unidentified_bound : volume s.unidentified ≤ s.loss * volume U := by
  have hs : s.unidentified ⊆ (s.unowned.biUnion s.allAligned) ∪
      L.biUnion (fun v => s.J.biUnion (s.conflict v)) := by
    intro ps hp
    obtain ⟨hm, v, hv, hall, hn⟩ := mem_filter.mp hp
    by_cases h : ∃ j ∈ s.J, s.owner j = some v
    · have hx : ¬ ∀ j ∈ s.J, ∀ u, s.owner j = some u → ps ∈ s.align u j → u = v :=
        fun e => hn ⟨h, e⟩
      push Not at hx
      obtain ⟨j, hj, u, hu, he, hne⟩ := hx
      exact mem_union_right _ (mem_biUnion.mpr ⟨v, hv, mem_biUnion.mpr
        ⟨j, hj, mem_filter.mpr ⟨hm, hall j hj, u, hu, hne, he⟩⟩⟩)
    · push Not at h
      exact mem_union_left _ (mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨hv, h⟩,
        mem_filter.mpr ⟨hm, hall⟩⟩)
  rw [loss, add_mul]
  exact (mono hs).trans ((union_le _ _).trans (add_le_add s.unowned_bound s.misidentified_bound))

end Search
end PrimeCover.SieveTree.Boxes
