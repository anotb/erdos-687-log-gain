/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.StopTree
public import Upstream.Moving
public import Upstream.StoppedValues

@[expose] public section

/-! # Positivity of the moving stop on the actual P006 cut -/
noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open LogarithmicBinScale LogarithmicBinEndpoints LogarithmicBinLabels LogarithmicBinPartition
open StoppedTraceSets StoppedTraceMembership StoppedCountVertex StoppedVertexHistory
open SourceStopPredicate ActualSourceStopBinding PrimeSideSupport FirstStopSemantics
open ErdosSourceReferenceMargin SourceRootReference MovingCandidateBands MarkedSourceSmallness
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Interior Boxes Stops

variable {z a C η D ξ κ ρ : ℝ} {K : ℕ} {f : ℕ → ℕ} {ps : Word}

def rule (a C η D κ ρ : ℝ) (hz : LargeAt K z) (ht : w z < z) (hx : 0 < ξ)
    (f : ℕ → ℕ) : Word → Prop :=
  stopCandidate (lengthAt a z) (w z) C η D (B z) ξ (κ*(Real.log (w z))^2)
    (ρ*κ*(Real.log (w z))^2) (LogarithmicBinEndpoints.lower (w z) z ξ) (width (w z) z ξ)
    (label (zero_lt_one.trans hz.one_lt_w) ht hx) f (origin z)

def stops (a C η D κ ρ : ℝ) (hz : LargeAt K z) (ht : w z < z) (hx : 0 < ξ)
    (f : ℕ → ℕ) : Box :=
  stopped (w z) (rule a C η D κ ρ hz ht hx f) (sourcePrimeSet (w z) z).card
    (originVertex z (lengthAt a z))

theorem stop_data {hz : LargeAt K z} {ht : w z < z} {hx : 0 < ξ}
    (hp : ps ∈ stops a C η D κ ρ hz ht hx f) :
    ps ∈ admissible z ∧ Even ps.length ∧ rule a C η D κ ρ hz ht hx f ps := by
  have h := (stopped_iff_reference_first (w z) (rule a C η D κ ρ hz ht hx f)
    (sourcePrimeSet (w z) z).card (originVertex z (lengthAt a z)) ps).mp hp
  have hfirst := actual_source_stops_first (lengthAt a z) (w z) C η D (B z) ξ
    (κ*(Real.log (w z))^2) (ρ*κ*(Real.log (w z))^2)
    ((lengthAt a z:ℝ)*SmallSieveFinite.smallEuler ⌊w z⌋₊)
    (LogarithmicBinEndpoints.lower (w z) z ξ) (width (w z) z ξ)
    (label (zero_lt_one.trans hz.one_lt_w) ht hx) f (origin z) (sourcePrimeSet (w z) z) hp
  refine ⟨by rw [admitted_eq]; exact h.2.1, ?_, hfirst.2.1⟩
  rcases Nat.even_or_odd ps.length with hh | ⟨n, hn⟩
  · exact hh
  · have hs := hfirst.1
    rw [terminal_side_after, hn] at hs
    change sideAfter .even (2*n+1) = .even at hs
    rw [sideAfter_odd] at hs
    contradiction

theorem above (K : ℕ) (hD : 0 ≤ D) (hx : 0 < ξ) (hx' : ξ ≤ 1) (hk : 0 < κ) :
    ∀ᶠ z : ℝ in atTop, ∀ hz : LargeAt K z, ∀ ht : w z < z, ∀ a C η ρ : ℝ, ∀ f : ℕ → ℕ,
      Above K z (stops a C η D κ ρ hz ht hx f) := by
  filter_upwards [tendsto_w_atTop.eventually (moving_candidate_node_window hD hx hx' hk),
    tendsto_w_atTop.eventually (moving_compact_gap_small (6*((K:ℝ)+1)) hk),
    (Real.tendsto_log_atTop.comp tendsto_w_atTop).eventually (eventually_ge_atTop 1),
    source_root_eventually_data] with z hmove hwide hlog hroot
  obtain ⟨_, hnode⟩ := hmove
  intro hz ht a C η ρ f
  refine ⟨fun _ hp => (stop_data hp).1, ?_, fun _ hp => (stop_data hp).2.1, ?_⟩
  · intro ps hp qs hq rest heq
    exact stopped_prefix_free (w z) (rule a C η D κ ρ hz ht hx f)
      (sourcePrimeSet (w z) z).card (originVertex z (lengthAt a z)) hp hq ⟨rest, heq⟩
  · intro ps hp
    obtain ⟨hps, _, hcan⟩ := stop_data hp
    have hcomp : Real.log (B z) ≤ 2*Real.log (w z) := hroot.2.2.2.2.1
    obtain ⟨hlo, _, hr, _, hcons, _, _, _⟩ :=
      hnode z ht (B z) hcomp (lengthAt a z) C η (ρ*κ*(Real.log (w z))^2) f (origin z) ps hcan
    have hs : ξ / Real.log (w z) ≤ 1 := (div_le_self hx.le hlog).trans hx'
    let t := PrimeHistories.terminal (w z) (origin z) ps
    have hcut : (K : ℝ) < t.cutoff := by
      change (6:ℝ)*((K:ℝ)+1) < 6*(κ*(Real.log (w z))^2) at hwide
      unfold t
      linarith only [hs, hlo, hwide]
    have hratio : 1 < t.ratio := by unfold t; linarith only [hr]
    rw [← gap_admitted hz hps]
    change (K : ℝ) < t.gap
    change t.cutoff = t.gap / t.ratio at hcons
    rw [hcons, lt_div_iff₀ (zero_lt_one.trans hratio)] at hcut
    exact (le_mul_of_one_le_right (Nat.cast_nonneg K) hratio.le).trans_lt hcut

theorem profitable (a : ℝ) (ha : 2 ≤ a) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1/4 ∧ ∀ C : ℝ, 0 ≤ C →
      ∃ κ : ℝ, 0 < κ ∧ ∀ K : ℕ, ∀ D η ξ ρ : ℝ, 0 ≤ D → 0 ≤ η → η ≤ η₀ →
      ∀ hx : 0 < ξ, ξ ≤ 1 → 1 < ρ → ∀ᶠ z : ℝ in atTop,
      ∀ hz : LargeAt K z, ∀ ht : w z < z, ∀ f : ℕ → ℕ,
        Profitable K a z f (select (stops a C η D κ ρ hz ht hx f)) := by
  obtain ⟨η₀, hη, hη', h⟩ := Moving.corrected_stops a ha
  refine ⟨η₀, hη, hη', ?_⟩
  intro C hC
  obtain ⟨k, hk, hcorrect⟩ := h C hC
  have hk' : 0 < 2*k := by positivity
  refine ⟨2*k, hk', ?_⟩
  intro K D η ξ ρ hD hη0 hη1 hx hx' hρ
  filter_upwards [above K hD hx hx' hk', hcorrect D hD η hη0 hη1 ξ hx hx' ρ hρ]
    with z hab hsum
  obtain ⟨_, _, hs⟩ := hsum
  intro hz ht f
  have hw := hab hz ht a C η ρ f
  apply hw.profitable hz
  refine le_trans (hs f) (le_of_eq ?_)
  exact sum_congr rfl fun _ hp => difference_eq f a hz (hw.admitted hp)

end PrimeCover.SieveTree.Frozen.Source
