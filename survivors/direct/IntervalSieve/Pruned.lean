module

public import IntervalSieve.Targets
public import PrimeCover.Boundary

@[expose] public section

/-! # Retaining every stop group whose first prime is in a selected bin

The cut definitions adapt Hoonseok Yoon's PrimeCover.Reduction and
PrimeCover.Boundary, Apache 2.0. We keep the full-tree nonnegative costs.
Only the signed gain is restricted, by a predicate on the first prime.
-/
noncomputable section
open Filter Finset PrimeCover.SieveTree
open scoped Classical
namespace PrimeCover.IntervalSieve

def Separates (k : ℕ) (z : ℝ) (keep : ℕ → Bool) : Prop :=
  ∀ p : ℕ, p.Prime → ⌊w z⌋₊ < p → p ≤ ⌊z⌋₊ →
    ((p : ℝ) ≤ fringe k z → keep p) ∧ (2 * fringe k z < (p : ℝ) → keep p = false)

def retained (keep : ℕ → Bool) (v : Node) : Bool :=
  keep (v.path.reverse.headD 0)

def gain (a z : ℝ) (f : ℕ → ℕ) (e : Node → Bool) (keep : ℕ → Bool) (u : Node) : ℝ :=
  if retained keep u then earlyGain f (admission z) (sieveMass a z) e u else 0

def PrunedProfit (k K : ℕ) (a z : ℝ) (f : ℕ → ℕ) (e : Node → Bool) : Prop :=
  (∀ u, e u → Even u.path.length) ∧ e (start a z f) = false ∧
  ∃ keep : ℕ → Bool, Separates k z keep ∧
    0 ≤ ∑ u ∈ terminal K a z f e, gain a z f e keep u

def PrunedAt (k K : ℕ) (c a z : ℝ) (f : ℕ → ℕ) : Prop :=
  let v := start a z f
  let μ := sieveMass a z
  let inc := admission z
  let budget := c * (lengthAt a z : ℝ) * V₀ z / B z ^ 2
  let cap : Node → ℕ := fun _ => K + 1
  ∃ (stop early good : Node → Bool) (n : ℕ) (keep : ℕ → Bool),
    (∀ u, early u → Even u.path.length) ∧
    (∀ u, good u → Included f z (lengthAt a z) u ∧ residual z u ≤ K) ∧
    Separates k z keep ∧ stop v = false ∧ 0 < n ∧
    0 ≤ cutSum f inc stop 0 (gain a z f early keep) n v ∧
    cutSum f inc stop (fun u => |raw u - μ u|) 0 n v ≤ budget ∧
    cutSum f inc stop 0 (goodCost f inc μ early good cap) n v ≤ budget ∧
    cutSum f inc stop 0 (badCost f inc μ early good) n v ≤ budget

def PrunedEstimates (k : ℕ) (c : ℝ) : Prop :=
  ∀ a : ℝ, 2 ≤ a → ∃ K : ℕ, ∀ᶠ z : ℝ in atTop, ∀ f : ℕ → ℕ, PrunedAt k K c a z f

end PrimeCover.IntervalSieve
