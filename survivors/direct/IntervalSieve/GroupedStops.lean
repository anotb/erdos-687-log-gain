/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0

Adapted from PrimeCover.StopTree, Above.profitable. The full cut and
the stopping function are unchanged. A first-prime mask is inserted
only into the early gain, and we explicitly exclude a stop at the root.
-/
module

public import IntervalSieve.Pruned
public import PrimeCover.StopTree

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace PrimeCover.SieveTree.Stops
open Frozen Interior Boxes IntervalSieve

/-- Transfer a masked word correction to the actual terminal nodes using
the original, unpruned bijection between stopped words and early stops. -/
theorem pruned_of_words {K k : ℕ} {a z : ℝ} {f : ℕ → ℕ} {E : Finset (List ℕ)}
    {e : Node → Bool} (heven : ∀ u, e u → Even u.path.length)
    (hroot : e (start a z f) = false)
    (hwords : earlyStops K a z f e = E.image (restore f z (lengthAt a z)))
    (keep : ℕ → Bool) (hsep : Separates k z keep)
    (hc : 0 ≤ ∑ ps ∈ E, if keep (ps.headD 0) then
      count f (restore f z (lengthAt a z) ps) -
        reference f (admission z) (sieveMass a z) (restore f z (lengthAt a z) ps)
      else 0) :
    PrunedProfit k K a z f e := by
  refine ⟨heven, hroot, keep, hsep, ?_⟩
  let reward := fun u => if retained keep u then
    count f u - reference f (admission z) (sieveMass a z) u else 0
  have eq (u : Node) : gain a z f e keep u = if e u then reward u else 0 := by
    simp only [gain, earlyGain, reward]
    split_ifs <;> rfl
  simp_rw [eq]
  rw [← sum_filter]
  change 0 ≤ ∑ u ∈ earlyStops K a z f e, reward u
  have hi : Set.InjOn (restore f z (lengthAt a z)) E := by
    intro x _ y _ hxy
    simpa only [restore_path, List.reverse_reverse] using
      congrArg (fun u : Node => u.path.reverse) hxy
  rw [hwords, sum_image hi]
  simpa only [reward, retained, restore_path, List.reverse_reverse] using hc

/-- The selected family is the full family throughout the cut. Only the
word correction uses the mask. -/
theorem Above.profitable_pruned {K k : ℕ} {a z : ℝ} {f : ℕ → ℕ} {E : Box}
    (h : Above K z E) (hz : LargeAt K z) (hne : [] ∉ E)
    (keep : ℕ → Bool) (hsep : Separates k z keep)
    (hc : 0 ≤ ∑ ps ∈ E, if keep (ps.headD 0) then
      count f (restore f z (lengthAt a z) ps) -
        reference f (admission z) (sieveMass a z) (restore f z (lengthAt a z) ps)
      else 0) :
    PrunedProfit k K a z f (select E) := by
  refine pruned_of_words ?_ ?_ (h.words hz a f) keep hsep hc
  · intro u hu
    simpa only [List.length_reverse] using h.even _ ((select_iff ..).mp hu)
  · simp [select, start, root, hne]

end PrimeCover.SieveTree.Stops

