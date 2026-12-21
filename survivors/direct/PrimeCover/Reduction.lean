/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Consequences
public import PrimeCover.Depth

@[expose] public section

/-! # Analytic estimates at the cut

The reference estimate does not use the counting exponent or any assignment.
The second hypothesis concerns actual finite sums, uniform in the assignment.
The complete proof supplies both inputs in Upstream.Main. -/

noncomputable section
open Filter
namespace PrimeCover
open SieveTree

/-- The reference estimate of Section 2, at the original length. -/
def ReferenceMargin (c : ℝ) : Prop :=
  ∀ᶠ z : ℝ in atTop, 4 * c / B z ^ 2 ≤ polynomial (fun _ => 0) (admission z)
    (root (fun _ => 0) ⌊w z⌋₊ ⌊z⌋₊ (lengthAt 2 z))

/-- One cut at the counting length. A boundary vertex is early, good, or
exceptional (neither). The two classifiers may be taken false off the cut. -/
def CutAt (K : ℕ) (c a z : ℝ) (f : ℕ → ℕ) : Prop :=
  let v := root f ⌊w z⌋₊ ⌊z⌋₊ (lengthAt a z)
  let μ := sieveMass a z
  let inc := admission z
  let budget := c * (lengthAt a z : ℝ) * V₀ z / B z ^ 2
  let cap : Node → ℕ := fun _ => K + 1
  ∃ (stop early good : Node → Bool) (n : ℕ),
    (∀ u, early u → Even u.path.length) ∧
    (∀ u, good u → Included f z (lengthAt a z) u ∧ residual z u ≤ K) ∧
    0 ≤ cutSum f inc stop 0 (earlyGain f inc μ early) n v ∧
    cutSum f inc stop (fun u => |raw u - μ u|) 0 n v ≤ budget ∧
    cutSum f inc stop 0 (goodCost f inc μ early good cap) n v ≤ budget ∧
    cutSum f inc stop 0 (badCost f inc μ early good) n v ≤ budget

def CutEstimates (c : ℝ) : Prop :=
  ∀ a : ℝ, 2 ≤ a → ∃ K : ℕ, ∀ᶠ z : ℝ in atTop, ∀ f : ℕ → ℕ, CutAt K c a z f

/-- Assembly at the exact real cutoff and natural interval length. -/
theorem explicit_of_estimates {c : ℝ}
    (href : ReferenceMargin c) (hcost : CutEstimates c) :
    ∀ a : ℝ, 2 ≤ a → ∀ᶠ z : ℝ in atTop, ∀ f : ℕ → ℕ,
      c * (lengthAt a z : ℝ) * V₀ z / (B z) ^ 2 ≤
        ((survivors ⌊z⌋₊ (lengthAt a z) f).card : ℝ) := by
  intro a ha
  unfold ReferenceMargin at href
  obtain ⟨K, hk⟩ := hcost a ha
  filter_upwards [href, hk, eventually_included_depth K, tendsto_w_atTop.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1 : ℝ)] with z hm hcostz hdepth hw hll hl hz
  intro f
  have hwlog : w z ≤ Real.log z :=
    div_le_self (by linarith) (one_le_pow₀ (show 1 ≤ Real.log (Real.log z) from hll))
  have hx : ⌊w z⌋₊ ≤ ⌊z⌋₊ :=
    Nat.floor_mono (hwlog.trans ((Real.log_le_sub_one_of_pos (by linarith : 0 < z)).trans
      (by linarith)))
  have hv : 0 ≤ V₀ z := le_trans (one_div_nonneg.mpr (by linarith)) (euler_lower hw)
  obtain ⟨stop, early, good, n, he, hg, hu, hi, hgood, hbad⟩ := hcostz f
  refine assembly_bound f (admission z) stop (sieveMass a z) early good (fun _ => K + 1)
    he (fun u hu => hdepth f _ u (hg u hu).1 (hg u hu).2) hx n
    (c * (lengthAt a z : ℝ) * V₀ z / B z ^ 2) ?_ hu hi hgood hbad
  rw [root_reference_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (mul_nonneg (Nat.cast_nonneg _) hv))
  exact le_of_eq (by ring)

theorem survival_of_estimates {c : ℝ} (hc : 0 < c)
    (href : ReferenceMargin c) (hcost : CutEstimates c) : Survival :=
  ⟨c, hc, explicit_of_estimates href hcost⟩

theorem main_of_estimates {c : ℝ} (hc : 0 < c)
    (href : ReferenceMargin c) (hcost : CutEstimates c) : Main :=
  main_of_survival (survival_of_estimates hc href hcost)

end PrimeCover
