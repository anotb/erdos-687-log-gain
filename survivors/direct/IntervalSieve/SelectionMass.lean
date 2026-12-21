/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0

Adapted from PrimeCover/FrozenMarks.lean and PrimeCover/FrozenBoxes.lean.
The selected stop and its pruned profit pass unchanged to the boundary.
-/
module

public import PrimeCover.FrozenBoxes
public import IntervalSieve.SelectionBoundary

@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical
namespace PrimeCover.IntervalSieve
open SieveTree SieveTree.Frozen

/-- The mass bound concerns the full set of failed words even when the
gain is restricted. The bin width is chosen before the cutoff. -/
def PrunedMass (k : ℕ) : Prop :=
  ∀ a : ℝ, 2 ≤ a → ∀ᶠ K : ℕ in atTop, ∀ δ τ : ℝ, 0 < δ → 0 < τ →
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ δ ∧ ∀ᶠ z : ℝ in atTop, ∀ f : ℕ → ℕ, ∃ e : Node → Bool,
      PrunedProfit k K a z f e ∧ B z ^ 2 * wordMass (failures a z δ ξ K f e) ≤ τ

theorem boundary_of_mass {k : ℕ} (h : PrunedMass k) : PrunedBoundary k := by
  intro a ha
  filter_upwards [h a ha, eventually_ge_atTop ⌈12 * (9 : ℝ) ^ a + 4⌉₊] with K hK hlarge
  intro ε τ hε hτ
  obtain ⟨ξ, hx, hx', htest⟩ := hK (tolerance K ε) τ (tolerance_pos K hε) hτ
  filter_upwards [htest, eventually_LargeAt K,
    exceptional_miss (Nat.ceil_le.mp hlarge) hε hx.le hx'] with z hsel hz hmiss
  intro f
  obtain ⟨e, hp, hmass⟩ := hsel f
  refine ⟨e, hp, ?_⟩
  have hB : 0 < B z := div_pos (Real.log_pos hz.one_lt) (Real.log_pos hz.one_lt_w)
  rw [failure_mass hz, mul_comm, ← le_div_iff₀ (sq_pos_of_pos hB)] at hmass
  refine le_trans ?_ hmass
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro v hv
  obtain ⟨hi, hfail⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hi, hmiss f v hfail⟩

end PrimeCover.IntervalSieve
