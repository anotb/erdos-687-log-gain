/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Prune
public import Upstream.PruneProduct
public import Upstream.PruneSearch

@[expose] public section

/-! # Uniform pruning of eligible lists in geometric source boxes

The output cardinality bound depends only on the discarded volume fraction.
Neither the polynomial exponent nor the assignment is required to be small.
-/

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosSubsetWord ErdosInverseAlignment ErdosPrimeInputs.HarmonicPrimeMeasure
open LogarithmicBinScale LogarithmicBinEndpoints LogarithmicBinLabels LogarithmicBinPartition
open LogarithmicBinMaps SourceStopPredicate ActualBinOwners PrimeBinRepresentatives
open PaperOwnerHeight PaperBinOwners CorrectSearchTags
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Boxes

theorem filter_same (F : Box) (A : Word → Prop) (d d' : DecidablePred A) :
    @Finset.filter _ A d F ⊆ @Finset.filter _ A d' F := by
  rw [Subsingleton.elim d d']

/-- Prune all eligible rational candidates simultaneously in a geometric
box, absorbing the discarded words in a prescribed fraction of its volume. -/
theorem eventual_prune {K : ℕ} {C Cs ξ d θ : ℝ}
    (_hK : 3 ≤ (K:ℝ)) (hC : 1 ≤ C) (hCs : 0 ≤ Cs)
    (hx : 0 < ξ) (hx1 : ξ ≤ 1) (hd : 0 < d) (ht : 0 < θ) :
    ∀ᶠ z : ℝ in atTop, ∀ hz : LargeAt K z, ∀ htop : w z < z,
      ∀ α L : ℝ, ∀ m ∈ indices hz htop hx C L α,
      ∀ Y : ℕ, Y ≤ lengthAt 2 z → ∀ f : ℕ → ℕ,
      ∀ Q : Finset ℚ, (Q.card:ℝ) ≤ w z ^ d → (∀ v ∈ Q, eligible Y (w z) Cs v) →
      ∃ S ⊆ Q, S.card ≤ ⌈4 / θ⌉₊ ∧
        volume ((full z ξ m).filter fun ps => ∃ v ∈ Q \ S,
          ∀ p ∈ ps, Cs < primeExponent (w z) p → aligns (sourceClass f) v p)
          ≤ θ * volume (full z ξ m) := by
  have hsearch : ∀ᶠ z : ℝ in atTop, Cs ≤ (w z)^((1/4:ℝ)) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_w_atTop).eventually_ge_atTop Cs
  filter_upwards [eventual_two_search (K := K) hC hx hx1,
    tendsto_w_atTop.eventually (eventual_search_share hCs (show 0 < ξ / 4 by positivity) hd),
    literal_source_floor_height, paper_bin_span hx hx1, hsearch]
    with z htwo hshare hheight hspan hsearch
  intro hz htop α L m hm Y hY f Q hQ he
  obtain ⟨i,hi,j,hj,hij,hmi,hmj⟩ := htwo hz htop α L m hm
  have h0 := zero_lt_one.trans hz.one_lt_w
  have hw := common_width_bounds h0 htop hx hx1 hspan.2.2
  have hup : (Y:ℝ) ≤ Real.exp ((w z)^2) := by
    rw [referenceLength_eq] at hY
    exact (Nat.cast_le.mpr hY).trans hheight
  have hbin (k : Fin (binCount (w z) z ξ)) (hk : k ∈ occupiedSearch (w z) z ξ m) :
      0 < PrimeBinAlignmentMass.mass (globalBins (w z) z ξ k) ∧
      (∑ v ∈ Q, share (globalBins (w z) z ξ k) (sourceClass f) v) ≤ 2 := by
    have hR : 0 < LogarithmicBinEndpoints.lower (w z) z ξ k := endpoint_pos h0 _
    exact hshare Y _ _ (Nat.cast_nonneg _) hup
      (searchBin_lower hz.one_lt_w hR (mem_filter.mp hk).2.1)
      hw.2.1 (hw.2.2.1.trans hx1) (sourceClass f) Q hQ he
  have hhigh (k : Fin (binCount (w z) z ξ)) (hk : k ∈ occupiedSearch (w z) z ξ m)
      (p : ℕ) (hp : p ∈ globalBins (w z) z ξ k) : Cs < primeExponent (w z) p := by
    have hR : 0 < LogarithmicBinEndpoints.lower (w z) z ξ k := endpoint_pos h0 _
    have hs := (mem_filter.mp hk).2.1
    change (w z)^((1/4:ℝ)) ≤ leftExponent (w z) (LogarithmicBinEndpoints.lower (w z) z ξ k) at hs
    exact (hsearch.trans hs).trans_lt (bin_exponent_bounds hz.one_lt_w hR hw.1.le hp).1
  have hdj : Pairwise (fun k l => Disjoint (globalBins (w z) z ξ k) (globalBins (w z) z ξ l)) :=
    fun k l h => bins_pairwise_disjoint h0 htop hx k l h
  let A (v : ℚ) (ps : Word) : Prop :=
    ∀ p ∈ ps, Cs < primeExponent (w z) p → aligns (sourceClass f) v p
  have hbi := hbin i hi
  have hbj := hbin j hj
  have hpr := Boxes.prune (full z ξ m) Q A
    (share (globalBins (w z) z ξ i) (sourceClass f))
    (share (globalBins (w z) z ξ j) (sourceClass f)) ht
    (fun _ _ => share_nonneg _ _ _) (fun _ _ => share_nonneg _ _ _) hbi.2 hbj.2
  have hb (v : ℚ) (_ : v ∈ Q) := two_share_bound _ m hdj i j hij hmi hmj
    hbi.1 hbj.1 (sourceClass f) v (A v) (fun _ hps p hp h =>
      hps p hp (h.elim (hhigh i hi p) (hhigh j hj p)))
  obtain ⟨S,hS,hcard,hrest⟩ := hpr hb
  refine ⟨S,hS,hcard,(Boxes.mono ?_).trans hrest⟩
  exact filter_same _ _ _ _

end PrimeCover.SieveTree.Frozen.Source
