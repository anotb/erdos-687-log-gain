/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.StopActual
public import Upstream.Margin
public import OAI.NumberTheory.Jacobsthal.Paths.ExpandedHardCapture

@[expose] public section

/-! # Reduction to local alignment on a single full box

The list may depend on the whole box and on the prescribed residues.
Its bound is chosen before the real cutoff and before the assignment.
The selection of a profitable stop is not part of the local estimate.
-/
noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open LogarithmicBinScale LogarithmicBinEndpoints LogarithmicBinLabels LogarithmicBinPartition
open ActualRegularBoxes ActualWordSelection SourceStopPredicate ActualBinOwners
open RegularStoppedEvent StoppedGeometryInvariance PaperRegularStopping
open ErdosInverseAlignment ErdosPrimeInputs.HarmonicPrimeMeasure SourceRootReference
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Interior Boxes Stops

variable {K H : ℕ} {a z C D L α ξ κ ρ η θ δ σ τ M : ℝ}
  {f : ℕ → ℕ} {ps : Word} {U : Box}

def agrees (z C : ℝ) (f : ℕ → ℕ) (v : ℚ) (ps : Word) : Prop :=
  ∀ p ∈ ps, C < primeExponent (w z) p → aligns (sourceClass f) v p

def uncovered (K : ℕ) (a z C δ ξ : ℝ) (f : ℕ → ℕ) (U : Box) (S : Finset ℚ) :=
  U.filter fun ps => signal K a z δ ξ f ps ∧ ¬ ∃ v ∈ S, agrees z C f v ps

def ListAt (H : ℕ) (C θ : ℝ) (K : ℕ) (a z δ ξ : ℝ) (f : ℕ → ℕ) (U : Box) : Prop :=
  ∃ S : Finset ℚ, S.card ≤ H ∧ (∀ v ∈ S, eligible (lengthAt a z) (w z) C v) ∧
    volume (uncovered K a z C δ ξ f U S) ≤ θ * volume U

def rangeLimit (K : ℕ) : ℝ := 2 * ((K : ℝ) + 11) + 5

def relevant (hz : LargeAt K z) (ht : w z < z) (hx : 0 < ξ) (D α : ℝ) :=
  active z K (regular hz ht hx D (rangeLimit K) α)
    (indices hz ht hx D (rangeLimit K) α) (full z ξ)

/-- This condition involves neither the stopping mechanism nor the cut.
It only compares the frozen tests with a list of possible alignments. -/
def BoundedLists : Prop :=
  ∀ a : ℝ, 2 ≤ a → ∀ᶠ K : ℕ in atTop, ∀ δ θ : ℝ, 0 < δ → 0 < θ →
    ∀ D α : ℝ, 1 ≤ D → 0 < α → α ≤ 1/400 →
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, ∀ hx : 0 < ξ, ξ ≤ ξ₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ H : ℕ, ∀ᶠ z : ℝ in atTop, ∀ hz : LargeAt K z,
        ∀ ht : w z < z, (w z)^((1/4:ℝ)) ≤ α * B z →
        ∀ f : ℕ → ℕ, ∀ U ∈ relevant hz ht hx D α, ListAt H C θ K a z δ ξ f U

theorem first_no_stop (hz : LargeAt K z) (ht : w z < z) (hx : 0 < ξ)
    (hp : ps ∈ failures a z δ ξ K f (select (stops a C η D κ ρ hz ht hx f))) :
    ¬hasSourceStop hz.one_lt_w ht hx (lengthAt a z) C η D (B z)
      (κ*(Real.log (w z))^2) (ρ*κ*(Real.log (w z))^2) f (origin z) ps := by
  have ht' : ps ∈ trace K a z f (select (stops a C η D κ ρ hz ht hx f)) := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨v, (mem_filter.mp hv).1, rfl⟩
  intro h
  obtain ⟨pre, rest, he, hs⟩ := (hasSourceStop_iff_original_root hz.one_lt_w ht hx
    (lengthAt a z) C η D (B z) (κ*(Real.log (w z))^2) (ρ*κ*(Real.log (w z))^2)
    f (origin z) ps ∅ ((lengthAt a z:ℝ)*SmallSieveFinite.smallEuler ⌊w z⌋₊)).mp h
  have hh := trace_no_prefix ht' he
  have hsel : select (stops a C η D κ ρ hz ht hx f)
      (restore f z (lengthAt a z) pre) = true := by
    rw [select_iff, restore_path, List.reverse_reverse]
    exact hs
  exact Bool.false_ne_true (hh.symm.trans hsel)

theorem local_capture (hz : LargeAt K z) (ht : w z < z) (hx : 0 < ξ)
    (hcov : Cover z K τ M (regular hz ht hx D (rangeLimit K) α)
      (indices hz ht hx D (rangeLimit K) α) (full z ξ))
    (hθ : 0 ≤ θ)
    (hp : Profitable K a z f (select (stops a C η D κ ρ hz ht hx f)))
    (hl : ∀ U ∈ relevant hz ht hx D α, ListAt H C θ K a z δ ξ f U)
    (hm : ∀ Q : (Fin (binCount (w z) z ξ) → ℕ) → Finset ℚ,
      (∀ i, (Q i).card ≤ H) → (∀ i, ∀ v ∈ Q i, eligible (lengthAt a z) (w z) C v) →
      B z ^ 2 * wordMass (uncapturedRegular hz.one_lt_w ht hx (lengthAt a z) C η D
        (B z) K (κ*(Real.log (w z))^2) (ρ*κ*(Real.log (w z))^2) f (origin z) Q) ≤ σ) :
    Captured a z δ ξ θ σ K f (regular hz ht hx D (rangeLimit K) α)
      (indices hz ht hx D (rangeLimit K) α) (full z ξ) := by
  have hs (U : Box) : ∃ S : Finset ℚ, S.card ≤ H ∧
      (∀ v ∈ S, eligible (lengthAt a z) (w z) C v) ∧
      (U ∈ relevant hz ht hx D α → volume (uncovered K a z C δ ξ f U S) ≤ θ * volume U) := by
    by_cases h : U ∈ relevant hz ht hx D α
    · obtain ⟨S, hc, he, hq⟩ := hl U h
      exact ⟨S, hc, he, fun _ => hq⟩
    · exact ⟨∅, by simp, by simp, fun hh => (h hh).elim⟩
  choose S hc hel he using hs
  let Q := fun i => S (full z ξ i)
  let Y := uncapturedRegular hz.one_lt_w ht hx (lengthAt a z) C η D (B z) K
    (κ*(Real.log (w z))^2) (ρ*κ*(Real.log (w z))^2) f (origin z) Q
  refine ⟨_, Y, hp, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (wordMass_mono inter_subset_right) (sq_nonneg _)).trans
      (hm Q (fun i => hc _) (fun i => hel _))
  intro i hi
  let F := failures a z δ ξ K f (select (stops a C η D κ ρ hz ht hx f))
  let G := regular hz ht hx D (rangeLimit K) α
  let T := ((F ∩ G) \ Y) ∩ full z ξ i
  by_cases hn : T.Nonempty
  · obtain ⟨ps, hps⟩ := hn
    obtain ⟨hh, hu⟩ := mem_inter.mp hps
    obtain ⟨hf, hg⟩ := mem_inter.mp (mem_sdiff.mp hh).1
    have hgap := mem_failures hf hz
    have ha : full z ξ i ∈ relevant hz ht hx D α :=
      mem_filter.mpr ⟨mem_image_of_mem _ hi, ps, hu, hg, hgap.2.1, hgap.2.2.1⟩
    rw [← volume_eq, ← volume_eq]
    refine le_trans (Boxes.mono ?_) (he _ ha)
    intro qs hqs
    obtain ⟨hqs, hU⟩ := mem_inter.mp hqs
    obtain ⟨hqs, hnot⟩ := mem_sdiff.mp hqs
    obtain ⟨hf, hg⟩ := mem_inter.mp hqs
    refine mem_filter.mpr ⟨hU, (mem_failures hf hz).2.2.2, ?_⟩
    rintro ⟨v, hv, halign⟩
    apply hnot
    let lab := label (zero_lt_one.trans hz.one_lt_w) ht hx
    have hd := ErdosPrimeInputs.PrimePrefixMass.mem_decreasingPrefixes.mp
      (mem_filter.mp (mem_filter.mp hg).1).1
    have hi' : wordMultiplicity lab qs ∈ indices hz ht hx D (rangeLimit K) α :=
      mem_image.mpr ⟨qs, hg, rfl⟩
    have hm' : qs ∈ full z ξ (wordMultiplicity lab qs) := mem_image.mpr
      ⟨wordSelection lab qs, wordSelection_mem hz.one_lt_w ht hx qs hd.2,
        wordSelection_recovers lab qs hd.1⟩
    have hid : wordMultiplicity lab qs = i := by
      by_contra hn
      exact disjoint_left.mp (hcov.disjoint _ hi' _ hi hn) hm' hU
    refine mem_filter.mpr ⟨(mem_filter.mp hg).1, ⟨v, ?_, halign⟩,
      first_no_stop hz ht hx hf⟩
    change v ∈ S (full z ξ (wordMultiplicity lab qs))
    rwa [hid]
  · have he : T = ∅ := not_nonempty_iff_eq_empty.mp hn
    change wordMass T ≤ θ * wordMass (full z ξ i)
    rw [he, ← volume_eq, ← volume_eq, show volume ∅ = 0 by simp [volume]]
    exact mul_nonneg hθ (volume_nonneg _)

end PrimeCover.SieveTree.Frozen.Source
