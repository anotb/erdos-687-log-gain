/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.FrozenWords
public import PrimeCover.StopGain

@[expose] public section

/-! # The exceptional mass on whole boxes

A regular set is measured before imposing a test or a stopping rule.
Total box mass may count overlaps. Stops are only charged on the trace of
the actual cut. Both uses of the forward word have exactly weight 1/d.
-/
noncomputable section
open Finset Filter
open scoped Classical
namespace PrimeCover.SieveTree.Boxes
open Frozen Interior Stops

abbrev Word := List ℕ
abbrev Box := Finset Word

def weight (ps : Word) : ℝ := 1 / (ps.prod : ℝ)
def volume (F : Box) : ℝ := ∑ ps ∈ F, weight ps

theorem weight_nonneg (ps : Word) : 0 ≤ weight ps := by unfold weight; positivity
theorem volume_nonneg (F : Box) : 0 ≤ volume F := sum_nonneg (fun ps _ => weight_nonneg ps)

theorem mono {F G : Box} (h : F ⊆ G) : volume F ≤ volume G :=
  sum_le_sum_of_subset_of_nonneg h fun ps _ _ => weight_nonneg ps

theorem union_le (F G : Box) : volume (F ∪ G) ≤ volume F + volume G := by
  unfold volume
  refine le_trans (le_add_of_nonneg_right (volume_nonneg (F ∩ G))) (le_of_eq ?_)
  exact sum_union_inter

theorem union_bound {ι : Type} (I : Finset ι) (U : ι → Box) :
    volume (I.biUnion U) ≤ ∑ i ∈ I, volume (U i) := by
  induction I using Finset.induction_on with
  | empty => simp [volume]
  | @insert j I hj ih =>
    rw [biUnion_insert, sum_insert hj]
    exact (union_le _ _).trans (add_le_add le_rfl ih)

variable {K : ℕ} {a z δ ξ : ℝ} {f : ℕ → ℕ} {e : Node → Bool} {ps : Word}

def trace (K : ℕ) (a z : ℝ) (f : ℕ → ℕ) (e : Node → Bool) : Box :=
  (entries K a z f e).image fun u => u.path.reverse

theorem trace_range (hz : LargeAt K z) (h : ps ∈ trace K a z f e) :
    ps ∈ admissible z ∧ (K : ℝ) / 3 < wordGap z ps ∧ wordGap z ps ≤ K := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp h
  have h0 := is_entry hz hu
  rw [wordGap_path]
  exact ⟨h0.included.mem_prefixes hz, h0.range hz⟩

def signal (K : ℕ) (a z δ ξ : ℝ) (f : ℕ → ℕ) (ps : Word) : Prop :=
  miss f a z δ ξ K (restore f z (lengthAt a z) ps)

theorem trace_volume (hz : LargeAt K z) :
    reciprocalMass ((entries K a z f e).filter (miss f a z δ ξ K)) =
      volume ((trace K a z f e).filter (signal K a z δ ξ f)) := by
  have ht : (trace K a z f e).filter (signal K a z δ ξ f) =
      ((entries K a z f e).filter (miss f a z δ ξ K)).image fun u => u.path.reverse := by
    ext ps
    simp only [trace, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hm⟩
      unfold signal restore at hm
      rw [(is_entry hz hu).included.recover] at hm
      exact ⟨u, ⟨hu, hm⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hm⟩, rfl⟩
      refine ⟨⟨u, hu, rfl⟩, ?_⟩
      unfold signal restore
      rwa [(is_entry hz hu).included.recover]
  rw [ht, volume, sum_image (paths_injective (fun _ hu =>
    (is_entry hz (mem_filter.mp hu).1).included))]
  simp only [weight, reciprocalMass, List.prod_reverse]

/-- A witness for the hard entries of Section 6. The assignments f need
not be reduced modulo p. Alignment is expressed by integer divisibility. -/
def witness (a z C : ℝ) (f : ℕ → ℕ) (v : ℤ × ℕ) (ps : Word) : Prop :=
  0 < v.2 ∧ v.1.natAbs.Coprime v.2 ∧
  (v.2 : ℝ) ≤ w z ^ C ∧ |(v.1 : ℝ)| ≤ 2 * lengthAt a z * w z ^ C ∧
  ∀ p ∈ ps, w z ^ C < (p : ℝ) → (p : ℤ) ∣ (v.2 : ℤ) * f p - v.1

def hard (a z C : ℝ) (f : ℕ → ℕ) (L : Finset (ℤ × ℕ)) (ps : Word) : Prop :=
  ∃ v ∈ L, witness a z C f v ps

/-- A total error of at most r before the box, at most q per unit mass
within each box, and at most s on hard words still reached at the cut. -/
theorem total {I : Finset Box} {F : Box} {A : Word → Prop} {H : Box → Word → Prop}
    {q r s : ℝ} (hout : volume (F \ I.biUnion id) ≤ r)
    (hsoft : ∀ U ∈ I, volume (U.filter fun ps => A ps ∧ ¬ H U ps) ≤ q * volume U)
    (hhard : volume (F ∩ I.biUnion (fun U => U.filter (H U))) ≤ s) :
    volume (F.filter A) ≤ r + q * (∑ U ∈ I, volume U) + s := by
  let D := I.biUnion (fun U => U.filter fun ps => A ps ∧ ¬ H U ps)
  let E := F ∩ I.biUnion (fun U => U.filter (H U))
  have h : F.filter A ⊆ ((F \ I.biUnion id) ∪ D) ∪ E := by
    intro x hx
    obtain ⟨hx, ha⟩ := mem_filter.mp hx
    by_cases h : x ∈ I.biUnion id
    · obtain ⟨U, hu, hm⟩ := mem_biUnion.mp h
      by_cases he : H U x
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, mem_biUnion.mpr
          ⟨U, hu, mem_filter.mpr ⟨hm, he⟩⟩⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨U, hu, mem_filter.mpr ⟨hm, ha, he⟩⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩))
  refine (mono h).trans ((union_le _ _).trans (add_le_add ?_ hhard))
  refine (union_le _ _).trans (add_le_add hout ?_)
  rw [mul_sum]
  exact (union_bound _ _).trans (sum_le_sum hsoft)

/-- A sufficient local estimate. One extremal pair must work on each cell,
and the choice of cells is common to all the large and small prime tests. -/
theorem cell_estimate {U : Box} {cells : Finset Box} {q : ℝ} {H : Word → Prop}
    (hcover : U ⊆ cells.biUnion id)
    (hbudget : ∑ D ∈ cells, q * volume D ≤ q * volume U)
    (h : ∀ D ∈ cells, ∃ lo hi : Word,
        (∀ ps ∈ D, Bracket f z ξ K (lengthAt a z)
          (restore f z (lengthAt a z) lo) (restore f z (lengthAt a z) ps)
          (restore f z (lengthAt a z) hi)) ∧
        volume (D.filter fun ps => pairMarked f a z δ K (restore f z (lengthAt a z) ps)
          (restore f z (lengthAt a z) lo) (restore f z (lengthAt a z) hi) ∧ ¬ H ps) ≤
          q * volume D) :
    volume (U.filter fun ps => signal K a z δ ξ f ps ∧ ¬ H ps) ≤ q * volume U := by
  let V := fun D : Box => D.filter fun ps => signal K a z δ ξ f ps ∧ ¬ H ps
  have hs : (U.filter fun ps => signal K a z δ ξ f ps ∧ ¬ H ps) ⊆ cells.biUnion V := by
    intro ps hp
    obtain ⟨D, hd, hp'⟩ := mem_biUnion.mp (hcover (mem_filter.mp hp).1)
    exact mem_biUnion.mpr ⟨D, hd, mem_filter.mpr ⟨hp', (mem_filter.mp hp).2⟩⟩
  refine (mono hs).trans ((union_bound _ _).trans (le_trans (sum_le_sum ?_) hbudget))
  intro D hd
  obtain ⟨lo, hi, hb, hv⟩ := h D hd
  refine le_trans (mono ?_) hv
  intro ps hp
  obtain ⟨hp, hn, hH⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp, hn _ _ (hb ps hp), hH⟩

/-- The box estimates required at one fixed choice of parameters. Only the
full-box comparison uses a relative bound. Both excluded sets use absolute
mass, and the two excluded sets need not be disjoint. -/
structure Data (K : ℕ) (a z δ ξ τ : ℝ) (f : ℕ → ℕ) where
  early : Node → Bool
  key : Node → List ℕ × List ℕ × ℕ
  even : ∀ u, early u → Even u.path.length
  groups : ∀ j ∈ (earlyStops K a z f early).image key,
    Nonempty (Group a z f ((earlyStops K a z f early).filter fun u => key u = j))
  I : Finset Box
  C : ℝ
  L : Box → Finset (ℤ × ℕ)
  M : ℝ
  pos : 0 < M
  irregular : volume (trace K a z f early \ I.biUnion id) ≤ (τ / 3) / B z ^ 2
  full : ∑ U ∈ I, volume U ≤ M / B z ^ 2
  unaligned : ∀ U ∈ I,
    volume (U.filter fun ps => signal K a z δ ξ f ps ∧ ¬ hard a z C f (L U) ps) ≤
      τ / (3 * M) * volume U
  unstopped : volume (trace K a z f early ∩ I.biUnion (fun U =>
    U.filter (hard a z C f (L U)))) ≤ (τ / 3) / B z ^ 2

theorem Data.control {τ : ℝ} (D : Data K a z δ ξ τ f) (hτ : 0 < τ) (hz : LargeAt K z) :
    Profitable K a z f D.early ∧
    reciprocalMass ((entries K a z f D.early).filter (miss f a z δ ξ K)) ≤ τ / B z ^ 2 := by
  refine ⟨profitable_of_groups D.key D.even D.groups, ?_⟩
  rw [trace_volume hz]
  have hp := D.pos
  refine (total D.irregular D.unaligned D.unstopped).trans ?_
  calc
    _ ≤ (τ / 3) / B z ^ 2 + τ / (3 * D.M) * (D.M / B z ^ 2) + (τ / 3) / B z ^ 2 :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left D.full (by positivity))) le_rfl
    _ = _ := by rw [← mul_div_assoc, div_mul_eq_mul_div, mul_div_mul_right _ _ hp.ne']; ring

def Bounds : Prop :=
  ∀ a : ℝ, 2 ≤ a → ∀ᶠ K : ℕ in atTop, ∀ δ τ : ℝ, 0 < δ → 0 < τ →
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ δ ∧ ∀ᶠ z : ℝ in atTop, ∀ f : ℕ → ℕ,
      Nonempty (Data K a z δ ξ τ f)

theorem frozen_of_bounds (h : Bounds) : Frozen.Control := by
  intro a ha
  filter_upwards [h a ha] with K hK
  intro δ τ hδ hτ
  obtain ⟨ξ, hξ, hξ', htest⟩ := hK δ τ hδ hτ
  refine ⟨ξ, hξ, hξ', ?_⟩
  filter_upwards [htest, eventually_LargeAt K] with z hd hz
  intro f
  obtain ⟨D⟩ := hd f
  exact ⟨D.early, D.control hτ hz⟩

theorem cuts_of_bounds (hs : Interior.InputSieve) (ht : Interior.InputTail)
    (h : Bounds) {c : ℝ} (hc : 0 < c) : CutEstimates c :=
  Frozen.cuts_of_frozen hs ht (frozen_of_bounds h) hc

end PrimeCover.SieveTree.Boxes
