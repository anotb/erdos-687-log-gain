/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0

Adapted from Upstream/BoundedLists.lean, Upstream/ListCut.lean and
Upstream/StopActual.lean. We keep the stop fixed in the local estimate,
then attach its pruned profit separately.
-/
module

public import Upstream.BoundedLists
public import IntervalSieve.SelectionMass

@[expose] public section

/-! # Choosing the cut without changing the full-box geometry

The words, signals, list choices and stop used for the mass estimate all
belong to the original tree. The estimate does not use positivity. This
allows the proof to use a sum restricted by the first bin when the gain
is evaluated later.
-/

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open LogarithmicBinScale LogarithmicBinEndpoints LogarithmicBinLabels LogarithmicBinPartition
open ActualRegularBoxes ActualWordSelection SourceStopPredicate ActualBinOwners
open RegularStoppedEvent StoppedGeometryInvariance PaperRegularStopping
open ErdosInverseAlignment ErdosPrimeInputs.HarmonicPrimeMeasure SourceRootReference
open ErdosSourceReferenceMargin ErdosCorrectionLimit
open PrimeCover.IntervalSieve
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Interior Boxes Stops

variable {K H : ℕ} {a z C D α ξ κ ρ η θ δ σ τ M : ℝ} {f : ℕ → ℕ}

/-- Bound the failed entries for a specified stop. Neither a positive gain
nor the retention predicate is needed in this estimate. -/
private theorem selected_mass (hz : LargeAt K z) (ht : w z < z) (hx : 0 < ξ)
    (hcov : Cover z K τ M (regular hz ht hx D (rangeLimit K) α)
      (indices hz ht hx D (rangeLimit K) α) (full z ξ))
    (hθ : 0 ≤ θ)
    (hl : ∀ U ∈ relevant hz ht hx D α, ListAt H C θ K a z δ ξ f U)
    (hm : ∀ Q : (Fin (binCount (w z) z ξ) → ℕ) → Finset ℚ,
      (∀ i, (Q i).card ≤ H) → (∀ i, ∀ v ∈ Q i, eligible (lengthAt a z) (w z) C v) →
      B z ^ 2 * wordMass (uncapturedRegular hz.one_lt_w ht hx (lengthAt a z) C η D
        (B z) K (κ*(Real.log (w z))^2) (ρ*κ*(Real.log (w z))^2) f (origin z) Q) ≤ σ) :
    B z ^ 2 * wordMass (failures a z δ ξ K f (select (stops a C η D κ ρ hz ht hx f))) ≤
      τ + θ * M + σ := by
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
  let F := failures a z δ ξ K f (select (stops a C η D κ ρ hz ht hx f))
  refine hcov.charge (F := F) (H := Y) (fun _ hq => (mem_failures hq hz).1)
    (fun _ hq => (mem_failures hq hz).2.2.1) hθ ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (wordMass_mono inter_subset_right) (sq_nonneg _)).trans
      (hm Q (fun i => hc _) (fun i => hel _))
  intro i hi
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

/-- The selection only needs the grouped estimate for the original stop. -/
def GroupedProfit (k : ℕ) : Prop :=
  ∀ a : ℝ, 2 ≤ a →
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1/4 ∧ ∀ C : ℝ, 0 ≤ C →
      ∃ κ : ℝ, 0 < κ ∧ ∀ K : ℕ, ∀ D η ξ ρ : ℝ, 0 ≤ D → 0 ≤ η → η ≤ η₀ →
      ∀ hx : 0 < ξ, ξ ≤ 1 → 1 < ρ → ∀ᶠ z : ℝ in atTop,
      ∀ hz : LargeAt K z, ∀ ht : w z < z, ∀ f : ℕ → ℕ,
        PrunedProfit k K a z f (select (stops a C η D κ ρ hz ht hx f))

theorem mass_of_lists {k : ℕ} (hp₀ : GroupedProfit k) (h : BoundedLists) :
    PrunedMass k := by
  intro a ha
  filter_upwards [h a ha, eventually_ge_atTop 3] with K hK hk
  intro δ τ hδ hτ
  have hk' : 3 ≤ (K:ℝ) := by exact_mod_cast hk
  obtain ⟨M, hM, hgeom⟩ :=
    eventual_cover hk' (show 0 ≤ rangeLimit K by unfold rangeLimit; positivity)
  have ht : 0 < τ / 3 := by positivity
  obtain ⟨D, α, ξ₁, hD, hα, hα', hξ₁, hcover⟩ := hgeom (τ / 3) ht
  let θ := τ / (3 * M)
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨ξ₂, hξ₂, hlocal⟩ := hK δ θ hδ hθ D α hD hα hα'
  have hD' : 0 < D := one_pos.trans_le hD
  let ξ := min δ (min ξ₁ (min ξ₂ (min 1 (1 / (2*D)))))
  have hx : 0 < ξ := lt_min hδ (lt_min hξ₁ (lt_min hξ₂ (lt_min zero_lt_one (by positivity))))
  obtain ⟨hδ', h₁, h₂, hx', hmesh⟩ :
      ξ ≤ δ ∧ ξ ≤ ξ₁ ∧ ξ ≤ ξ₂ ∧ ξ ≤ 1 ∧ ξ ≤ 1/(2*D) := by
    simp only [ξ, min_le_iff, le_refl, true_or, or_true, and_self]
  have hsmall : 2 * D * ξ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hmesh
  obtain ⟨C, hC, H, htest⟩ := hlocal ξ hx h₂
  obtain ⟨η, hη, hη', hpos⟩ := hp₀ a ha
  obtain ⟨κ, hκ, hp⟩ := hpos C hC
  obtain ⟨ρ, hρ, hun⟩ := paper_regular_uncaptured_mass hk' hD hC hη
    (by linarith : η < 1/2) hx hx' hsmall H (τ/3) ht
  refine ⟨ξ, hx, hδ', ?_⟩
  filter_upwards [hcover ξ hx h₁, htest,
    hp K D η ξ ρ hD'.le hη.le le_rfl hx hx' (by linarith),
    hun κ hκ, actual_root_eventually (1/100),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
      with z hgeom htest hp hun hr hlog
  obtain ⟨hz, ht, hsearch, hc⟩ := hgeom
  intro f
  let e := select (stops a C η D κ ρ hz ht hx f)
  refine ⟨e, hp hz ht f, ?_⟩
  have hb : θ * M ≤ τ / 3 := by
    unfold θ
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hM.ne']
  refine le_trans (selected_mass (η := η) (κ := κ) (ρ := ρ) (σ := τ / 3)
    hz ht hx hc hθ.le (htest hz ht hsearch f) ?_) (by linarith only [hb])
  intro Q hcard hel
  obtain ⟨_, _, hmass⟩ := hun
  obtain ⟨_, _, _, hlo, hhi, _, hcons⟩ := hr
  have hY := length_le_reference ha hlog
  rw [referenceLength_eq] at hY
  exact hmass (lengthAt a z) hY (origin z) f rfl hlo hhi hcons rfl rfl Q
    (fun i _ => hcard i) (fun i _ => hel i)

end PrimeCover.SieveTree.Frozen.Source
