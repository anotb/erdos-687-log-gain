/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.FrozenBoxes
public import PrimeCover.BoxCut

@[expose] public section

/-! # Source box estimates at the actual stopping cut

The collection active G M box depends only on the reference parameters.
A full box is retained if it contains a regular word with gap in the
entry range. No test, assignment or stopping rule is used for selection.
-/

noncomputable section
namespace PrimeCover.SieveTree.Frozen
open Finset Filter Interior Boxes Stops
open scoped Classical

variable {ι : Type*} {f : ℕ → ℕ} {e : Node → Bool} {K : ℕ} {a z ξ δ τ D : ℝ}
  {G U : Box} {M : Finset ι} {box : ι → Box}

theorem volume_eq (F : Box) : volume F = wordMass F := by
  simp only [volume, weight, wordMass, weight_eq]

/-- Full boxes possibly contributing a regular entry. -/
def active (z : ℝ) (K : ℕ) (G : Box) (M : Finset ι) (box : ι → Box) : Finset Box :=
  (M.image box).filter fun U =>
    ∃ ps ∈ U, ps ∈ G ∧ (K : ℝ) / 3 < wordGap z ps ∧ wordGap z ps ≤ K

theorem mem_active (hu : U ∈ active z K G M box) :
    (∃ i ∈ M, box i = U) ∧
    ∃ ps ∈ U, ps ∈ G ∧ (K : ℝ) / 3 < wordGap z ps ∧ wordGap z ps ≤ K := by
  simpa only [active, mem_filter, mem_image] using hu

theorem Cover.active_range (h : Cover z K τ D G M box)
    (hu : U ∈ active z K G M box) :
    U ⊆ admissible z ∧
    (∀ ps ∈ U, ∀ qs ∈ U, ps.length = qs.length) ∧
    (∀ qs ∈ U, (K : ℝ) / 3 - 1 ≤ wordGap z qs ∧ wordGap z qs ≤ (K : ℝ) + 1) := by
  obtain ⟨⟨i, hi, rfl⟩, ⟨ps, hp, _, h₁, h₂⟩⟩ := mem_active hu
  refine ⟨h.admitted i hi, h.length i hi, ?_⟩
  intro qs hq
  obtain ⟨h₃, h₄⟩ := abs_le.mp (h.movement i hi ps hp qs hq)
  constructor <;> linarith

theorem Cover.active_cell (h : Cover z K τ D G M box)
    (hu : U ∈ active z K G M box) {F : Box} (hF : F ⊆ U) (hn : F.Nonempty)
    (hc : ∃ p, ∀ ps ∈ F, ∃ pre, ps = pre ++ [p])
    (hw : ∀ ps ∈ F, ∀ qs ∈ F, (ps.prod : ℝ) ≤ (1 + ξ) ^ 2 * qs.prod) :
    Cell z ξ K F := by
  obtain ⟨h₁, h₂, h₃⟩ := h.active_range hu
  exact ⟨hn, hF.trans h₁, hc, fun _ hp _ hq => h₂ _ (hF hp) _ (hF hq),
    hw, fun _ hp => h₃ _ (hF hp)⟩

theorem Cover.irregular (h : Cover z K τ D G M box) (hz : LargeAt K z) :
    volume (trace K a z f e \ (active z K G M box).biUnion id) ≤ τ / B z ^ 2 := by
  have hs : trace K a z f e \ (active z K G M box).biUnion id ⊆ trace K a z f e \ G := by
    intro ps hp
    obtain ⟨ht, hn⟩ := mem_sdiff.mp hp
    refine mem_sdiff.mpr ⟨ht, fun hg => hn ?_⟩
    obtain ⟨i, hi, hm⟩ := h.covered ps hg
    exact mem_biUnion.mpr ⟨box i, mem_filter.mpr ⟨mem_image.mpr ⟨i, hi, rfl⟩,
      ps, hm, hg, (trace_range hz ht).2⟩, hm⟩
  have hB : 0 < B z := div_pos (Real.log_pos hz.one_lt) (Real.log_pos hz.one_lt_w)
  refine (Boxes.mono hs).trans ?_
  rw [volume_eq, le_div_iff₀ (sq_pos_of_pos hB), mul_comm]
  exact h.defect _ (fun _ hp => (trace_range hz hp).1) (fun _ hp => (trace_range hz hp).2.2)

theorem Cover.full_mass (h : Cover z K τ D G M box) (hz : LargeAt K z) :
    ∑ U ∈ active z K G M box, volume U ≤ D / B z ^ 2 := by
  have hB : 0 < B z := div_pos (Real.log_pos hz.one_lt) (Real.log_pos hz.one_lt_w)
  calc
    _ ≤ ∑ U ∈ M.image box, volume U :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun U _ _ => volume_nonneg U)
    _ ≤ ∑ i ∈ M, volume (box i) := sum_image_le_of_nonneg (fun U _ => volume_nonneg U)
    _ ≤ _ := by
      simp only [volume_eq]
      rw [le_div_iff₀ (sq_pos_of_pos hB), mul_comm]
      exact h.total

/-- The remaining inputs after the regular and total mass estimates.
The list L can depend on a full box, and the stop is global. -/
structure Remaining (K : ℕ) (a z δ ξ θ σ : ℝ) (f : ℕ → ℕ) (I : Finset Box) where
  early : Node → Bool
  key : Node → List ℕ × List ℕ × ℕ
  C : ℝ
  L : Box → Finset (ℤ × ℕ)
  even : ∀ u, early u → Even u.path.length
  groups : ∀ j ∈ (earlyStops K a z f early).image key,
    Nonempty (Group a z f ((earlyStops K a z f early).filter fun u => key u = j))
  unaligned : ∀ U ∈ I,
    volume (U.filter fun ps => signal K a z δ ξ f ps ∧ ¬ hard a z C f (L U) ps) ≤
      θ * volume U
  unstopped : volume (trace K a z f early ∩ I.biUnion (fun U =>
    U.filter (hard a z C f (L U)))) ≤ σ / B z ^ 2

def Cover.toData (h : Cover z K (τ / 3) D G M box) (hz : LargeAt K z) (hD : 0 < D)
    (r : Remaining K a z δ ξ (τ / (3 * D)) (τ / 3) f (active z K G M box)) :
    Boxes.Data K a z δ ξ τ f where
  early := r.early
  key := r.key
  even := r.even
  groups := r.groups
  I := active z K G M box
  C := r.C
  L := r.L
  M := D
  pos := hD
  irregular := h.irregular hz
  full := h.full_mass hz
  unaligned := r.unaligned
  unstopped := r.unstopped

end PrimeCover.SieveTree.Frozen
