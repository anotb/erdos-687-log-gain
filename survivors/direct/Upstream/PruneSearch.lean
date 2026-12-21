/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.FrozenBoxes
public import OAI.NumberTheory.Jacobsthal.Paths.FullWordHighAlignment

@[expose] public section

/-! # Distinct singleton search bins in each geometric source box -/

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosCorrectionLimit ErdosSourceReferenceMargin
open ErdosSubsetWord ErdosSearchCount SourceNodeCoordinates StrongReferenceTransport
open GeometricBoxImages ActualRegularBoxes ActualPrefixClearance SafeAnchorSearchCount
open PaperMissingPrimeWindow
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source

theorem eventual_two_search {K : ℕ} {C ξ : ℝ} (hC : 1 ≤ C) (hx : 0 < ξ) (hx1 : ξ ≤ 1) :
    ∀ᶠ z : ℝ in atTop, ∀ hz : LargeAt K z, ∀ htop : w z < z,
      ∀ α L : ℝ, ∀ m ∈ indices hz htop hx C L α,
        ∃ i ∈ occupiedSearch (w z) z ξ m, ∃ j ∈ occupiedSearch (w z) z ξ m,
          i ≠ j ∧ m i = 1 ∧ m j = 1 := by
  have h0 := zero_le_one.trans hC
  have hlog := Real.tendsto_log_atTop.comp tendsto_w_atTop
  filter_upwards [tendsto_w_atTop.eventually (safe_anchor_search_count (K:ℝ) C h0),
    actual_root_eventually (1/100), rootB_tendsto.eventually (eventually_ge_atTop 3),
    Real.tendsto_log_atTop.eventually sourceW_le_sourceB_eventually,
    hlog.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (2/searchConstant))]
    with z hcount hroot hb3 hWB hl hlow
  intro hz htop α L m hm
  obtain ⟨hb, _, hcomp, hlo, hhi, _, hcons⟩ := hroot
  have hcoord := source_node_bounds hb (origin z) rfl hlo hhi hcons rfl
  have hstrong := source_strong_state hb3 (origin z) rfl hlo hcons rfl
  have hstart : w z ≤ (origin z).gap := hWB.trans hcoord.2.2.1
  have hreg := geometric_boxes_subset hz.one_lt_w htop hx (origin z) hm
  have ha := regular_boxes_anchors hz.one_lt_w htop hx h0 hcomp
    (source_mesh_clearance_condition hl hx.le hC) (origin z) m hreg
  have hs := regular_boxes_search_singletons hz.one_lt_w htop hx (origin z) m hreg
  have hcard := (hcount z (B z) ξ hz.one_lt_w htop hx hx1 hcomp (origin z)
    hcoord.1 hcons hstrong rfl (source_power hz) hstart m ha hs).1
  have htwo : (2:ℝ) ≤ searchConstant * Real.log (w z) := by
    rw [mul_comm]
    exact (div_le_iff₀ searchConstant_pos).mp hlow
  have hlt : 1 < (occupiedSearch (w z) z ξ m).card := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (htwo.trans hcard))
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hlt
  exact ⟨i,hi,j,hj,hij,hs i hi,hs j hj⟩

end PrimeCover.SieveTree.Frozen.Source
