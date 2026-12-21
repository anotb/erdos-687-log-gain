/-
Copyright 2026 OpenAI and Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0

Adapted from Hoonseok Yoon's Upstream.StopActual.profitable, using the
bin geometry of OpenAI's Jacobsthal development at
fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. This version keeps the original
stops while restricting the signed correction to the selected bins.
-/
module

public import IntervalSieve.GroupedMoving
public import IntervalSieve.GroupedStops
public import Upstream.StopActual

@[expose] public section

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open LogarithmicBinScale LogarithmicBinEndpoints LogarithmicBinLabels LogarithmicBinPartition
open scoped Classical

namespace PrimeCover.SieveTree.Frozen.Source
open Interior Boxes Stops IntervalSieve

/-- All parameter choices precede the mask. The bound on k matches the
selection interface. The group-sign argument itself also works at zero. -/
theorem profitable_pruned (k : ℕ) (_hk : 1 ≤ k) (a : ℝ) (ha : 2 ≤ a) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1/4 ∧ ∀ C : ℝ, 0 ≤ C →
      ∃ κ : ℝ, 0 < κ ∧ ∀ K : ℕ, ∀ D η ξ ρ : ℝ, 0 ≤ D → 0 ≤ η → η ≤ η₀ →
      ∀ hx : 0 < ξ, ξ ≤ 1 → 1 < ρ → ∀ᶠ z : ℝ in atTop,
      ∀ hz : LargeAt K z, ∀ ht : w z < z, ∀ f : ℕ → ℕ,
        PrunedProfit k K a z f (select (stops a C η D κ ρ hz ht hx f)) := by
  obtain ⟨η₀, hη, hη', h⟩ := Moving.corrected_stops_masked a ha
  refine ⟨η₀, hη, hη', ?_⟩
  intro C hC
  obtain ⟨t, ht, hcorrect⟩ := h C hC
  have ht' : 0 < 2*t := by positivity
  refine ⟨2*t, ht', ?_⟩
  intro K D η ξ ρ hD hη0 hη1 hx hx' hρ
  filter_upwards [above K hD hx hx' ht', hcorrect D hD η hη0 hη1 ξ hx hx' ρ hρ]
    with z hab hsum
  obtain ⟨_, _, hs⟩ := hsum
  intro hz htop f
  have hw := hab hz htop a C η ρ f
  let mask := fun i => decide (LogarithmicBinEndpoints.lower (w z) z ξ i ≤ fringe k z)
  let keep := fun p => mask (label (zero_lt_one.trans hz.one_lt_w) htop hx p)
  have hne : [] ∉ stops a C η D (2*t) ρ hz htop hx f :=
    fun hp => (stop_data hp).2.2.1 rfl
  refine hw.profitable_pruned hz hne keep (separates_bins k hz.one_lt_w htop hx hx') ?_
  refine (hs f mask).trans (le_of_eq (sum_congr rfl ?_))
  intro ps hp
  exact congrArg (fun x : ℝ => if keep (ps.headD 0) then x else 0)
    (difference_eq f a hz (hw.admitted hp))

end PrimeCover.SieveTree.Frozen.Source
