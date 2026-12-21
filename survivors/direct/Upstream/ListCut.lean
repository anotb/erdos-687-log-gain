/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.BoundedLists

@[expose] public section

/-! # From local alignment to the quantitative survivor bound

The window height, the box parameters and the list length are all fixed
before the real cutoff. We only use the inequality N ≤ N* when applying
the upstream capture theorem, not to infer survival on a shorter board.
-/
noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ActualBinOwners PaperRegularStopping ErdosSourceReferenceMargin ErdosCorrectionLimit
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Interior Boxes Stops

theorem control_of_lists (h : BoundedLists) : Control := by
  apply control_of_boxes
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
  obtain ⟨η, hη, hη', hpos⟩ := profitable a ha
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
  refine ⟨_, _, _, _, M, θ, hθ.le, ?_, hc, ?_⟩
  · unfold θ
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hM.ne']
  intro f
  refine local_capture hz ht hx hc hθ.le (hp hz ht f) (htest hz ht hsearch f) ?_
  intro Q hcard hel
  obtain ⟨_, _, hmass⟩ := hun
  obtain ⟨_, _, _, hlo, hhi, _, hcons⟩ := hr
  have hY := length_le_reference ha hlog
  rw [referenceLength_eq] at hY
  exact hmass (lengthAt a z) hY (origin z) f rfl hlo hhi hcons rfl rfl Q
    (fun i _ => hcard i) (fun i _ => hel i)

theorem cuts_of_lists (h : BoundedLists) {c : ℝ} (hc : 0 < c) : CutEstimates c :=
  cuts_of_frozen input_sieve input_tail (control_of_lists h) hc

end PrimeCover.SieveTree.Frozen.Source
namespace PrimeCover
open SieveTree.Frozen.Source

theorem main_of_lists (h : BoundedLists) : Main :=
  main_of_estimates coefficient_pos reference_margin (cuts_of_lists h coefficient_pos)

end PrimeCover
