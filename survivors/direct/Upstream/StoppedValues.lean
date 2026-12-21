/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.FrozenBoxes
public import OAI.NumberTheory.Jacobsthal.Paths.ActualTagFreezing

@[expose] public section

/-! # Exact P006 values on the OpenAI stopped trace

The length Y affects the initial mass and candidate set. The reference
node, gap and available primes are those of the original OpenAI root.
No comparison of different lengths enters either value identity.
-/

noncomputable section
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open StoppedCountAdapters StoppedVertexHistory LogarithmicBinPartition
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Interior

variable {z : ℝ} {K : ℕ} {ps : List ℕ}

def originVertex (z : ℝ) (Y : ℕ) : StoppedCountVertex.Vertex :=
  rootVertex (origin z) ∅ (sourcePrimeSet (w z) z)
    ((Y : ℝ) * SmallSieveFinite.smallEuler ⌊w z⌋₊)

/-- The exact finite sets, including the root with no required primes. -/
structure Matches (f : ℕ → ℕ) (Y : ℕ) (z : ℝ) (u : StoppedCountVertex.Vertex)
    (v : Node) : Prop where
  points : SievePartition.residueCandidates Y u.required
    (LargePrimeDeletion.cutoffPrimes ⌊w z⌋₊) f = v.points
  available : u.available = v.available
  side : u.node.side = if History.side v then .even else .odd

theorem Matches.step {f : ℕ → ℕ} {Y : ℕ} {u : StoppedCountVertex.Vertex} {v : Node}
    (h : Matches f Y z u v) (p : ℕ) :
    Matches f Y z (StoppedCountVertex.child (w z) u p) (child f v p) := by
  constructor
  · change SievePartition.residueCandidates Y (insert p u.required) _ f = _
    rw [SievePartition.residueCandidates_insert, h.points]
    change (v.points.filter (SievePartition.residueBad f p)) =
      v.points.filter fun n => n ≡ f p [MOD p]
    ext n
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  · exact congrArg (fun P : Finset ℕ => P.filter fun q => q < p) h.available
  · change u.node.side.flip = _
    rw [h.side, History.side_child]
    cases History.side v <;> rfl

theorem Matches.fold {f : ℕ → ℕ} {Y : ℕ} {u : StoppedCountVertex.Vertex} {v : Node}
    (h : Matches f Y z u v) (ps : List ℕ) :
    Matches f Y z (after (w z) u ps) (ps.foldl (child f) v) := by
  induction ps generalizing u v with
  | nil => exact h
  | cons p ps ih => exact ih (h.step p)

theorem origin_matches (f : ℕ → ℕ) (Y : ℕ) (z : ℝ) :
    Matches f Y z (originVertex z Y) (root f ⌊w z⌋₊ ⌊z⌋₊ Y) := by
  constructor
  · ext n
    simp [originVertex, rootVertex, root, PrimeCover.survivors, cutoff_eq,
      SievePartition.residueBad, Nat.ModEq, and_assoc]
  · exact (root_available_eq f z Y).symm
  · have hs : History.side (root f ⌊w z⌋₊ ⌊z⌋₊ Y) = true := by simp [History.side, root]
    rw [hs, ite_eq_left rfl]
    rfl

theorem after_matches (f : ℕ → ℕ) (Y : ℕ) (z : ℝ) (ps : List ℕ) :
    Matches f Y z (after (w z) (originVertex z Y) ps) (restore f z Y ps) :=
  (origin_matches f Y z).fold ps

theorem count_all (f : ℕ → ℕ) (Y : ℕ) (z : ℝ) (ps : List ℕ) :
    StoppedCountVertex.countSurvivors Y (LargePrimeDeletion.cutoffPrimes ⌊w z⌋₊) f
        (after (w z) (originVertex z Y) ps) = count f (restore f z Y ps) := by
  have h := after_matches f Y z ps
  rw [StoppedCountVertex.countSurvivors, h.points, h.available, count]
  congr 2
  ext n
  rw [SievePartition.mem_survivors, alive, Finset.mem_filter]
  rfl

theorem count_eq (f : ℕ → ℕ) (Y : ℕ) (_hz : LargeAt K z) (_hp : ps ∈ admissible z) :
    StoppedCountVertex.countSurvivors Y (LargePrimeDeletion.cutoffPrimes ⌊w z⌋₊) f
        (after (w z) (originVertex z Y) ps) = count f (restore f z Y ps) :=
  count_all f Y z ps

theorem scale_eq (f : ℕ → ℕ) (Y : ℕ) (z : ℝ) (ps : List ℕ) :
    (after (w z) (originVertex z Y) ps).scale =
      mass ((Y : ℝ) * V₀ z) (restore f z Y ps) := by
  rw [after_scale_product, mass, restore_prod, euler_eq]
  rfl

theorem reference_eq (f : ℕ → ℕ) (Y : ℕ) (hz : LargeAt K z) (hp : ps ∈ admissible z) :
    StoppedCountVertex.referenceValue (w z) (after (w z) (originVertex z Y) ps) =
      reference f (admission z) (mass ((Y : ℝ) * V₀ z)) (restore f z Y ps) := by
  have h := after_matches f Y z ps
  have hs := (restore_included f Y hz hp).safe hz
  have hg : (after (w z) (originVertex z Y) ps).node.gap = residual z (restore f z Y ps) := by
    rw [after_node, restore_gap]
    exact gap_admitted hz hp
  rw [StoppedCountVertex.referenceValue, scale_eq f, h.available, h.side, hg, reference_mass,
    History.polynomial_eq f hz.ref_pos hs.prod_pos (fun _ hm => hs.prime_pos hz.one_lt_w hm),
    History.polynomial_eq_O]

theorem difference_eq (f : ℕ → ℕ) (a : ℝ) (hz : LargeAt K z) (hp : ps ∈ admissible z) :
    StoppedCountVertex.countSurvivors (lengthAt a z) (LargePrimeDeletion.cutoffPrimes ⌊w z⌋₊) f
        (after (w z) (originVertex z (lengthAt a z)) ps) -
      StoppedCountVertex.referenceValue (w z) (after (w z) (originVertex z (lengthAt a z)) ps) =
    count f (restore f z (lengthAt a z) ps) -
      reference f (admission z) (sieveMass a z) (restore f z (lengthAt a z) ps) := by
  rw [count_all, reference_eq f _ hz hp]
  rfl

end PrimeCover.SieveTree.Frozen.Source
