/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.Prune
public import Upstream.PolynomialLists
public import Upstream.ListCut

@[expose] public section

/-! # A polynomial list at each full box suffices for the final bound -/

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ActualBinOwners
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Boxes Interior

private theorem discard {a z δ ξ C θ : ℝ} {K : ℕ} {f : ℕ → ℕ} {U : Box} {S Q : Finset ℚ}
    (hq : volume (uncovered K a z C δ ξ f U Q) ≤ θ/2 * volume U)
    (hs : volume (U.filter fun ps => ∃ v ∈ Q \ S, agrees z C f v ps) ≤ θ/2 * volume U) :
    volume (uncovered K a z C δ ξ f U S) ≤ θ * volume U := by
  let E := U.filter fun ps => ∃ v ∈ Q \ S, agrees z C f v ps
  have hsub : uncovered K a z C δ ξ f U S ⊆ uncovered K a z C δ ξ f U Q ∪ E := by
    intro ps hps
    obtain ⟨hp,hg,hno⟩ := mem_filter.mp hps
    by_cases h : ∃ v ∈ Q, agrees z C f v ps
    · obtain ⟨v,hv,ha⟩ := h
      exact mem_union_right _ (mem_filter.mpr ⟨hp,v,mem_sdiff.mpr
        ⟨hv,fun h => hno ⟨v,h,ha⟩⟩,ha⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hg,h⟩)
  refine (Boxes.mono hsub).trans ((Boxes.union_le _ _).trans ((add_le_add hq hs).trans ?_))
  exact le_of_eq (by ring)

/-- The output cardinality can be fixed before the cutoff is chosen. -/
theorem polynomial_to_bounded (h : PolynomialLists) : BoundedLists := by
  intro a ha
  filter_upwards [h a ha, eventually_ge_atTop 3] with K hK hk
  intro δ θ hδ ht D α hD hα hα'
  have hk' : 3 ≤ (K : ℝ) := by exact_mod_cast hk
  have hhalf : 0 < θ/2 := by positivity
  obtain ⟨ξ₀,hξ₀,hinput⟩ := hK δ (θ/2) hδ hhalf D α hD hα hα'
  refine ⟨min ξ₀ 1, lt_min hξ₀ zero_lt_one, ?_⟩
  intro ξ hx hξ
  obtain ⟨hξ',hx1⟩ := le_min_iff.mp hξ
  obtain ⟨C,hC,d,hd,hpoly⟩ := hinput ξ hx hξ'
  refine ⟨C,hC,⌈4 / (θ/2)⌉₊,?_⟩
  filter_upwards [hpoly, eventual_prune hk' hD hC hx hx1 hd hhalf,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with z hpoly hpr hlog
  intro hz htop hsearch f U hU
  obtain ⟨Q,hQ,he,hvol⟩ := hpoly hz htop hsearch f U hU
  obtain ⟨m,hm,rfl⟩ := (mem_active hU).1
  obtain ⟨S,hsub,hcard,hrest⟩ :=
    hpr hz htop α (rangeLimit K) m hm _ (length_le_reference ha hlog) f Q hQ he
  refine ⟨S,hcard,fun v hv => he v (hsub hv),discard hvol ((Boxes.mono ?_).trans hrest)⟩
  exact filter_same _ _ _ _

theorem cuts_of_polynomial (h : PolynomialLists) {c : ℝ} (hc : 0 < c) : CutEstimates c :=
  cuts_of_lists (polynomial_to_bounded h) hc

end PrimeCover.SieveTree.Frozen.Source

namespace PrimeCover
open SieveTree.Frozen.Source

theorem main_of_polynomial (h : PolynomialLists) : Main :=
  main_of_lists (polynomial_to_bounded h)

end PrimeCover
