/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Envelope
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-! # The finite vertices of an arbitrary cut

Weights can be summed on a set of paths without losing multiplicity. The
identification works for the interior and the boundary separately, for any
stopping rule, including those depending on the point set.
-/

noncomputable section
open Filter
open scoped Classical
namespace PrimeCover.SieveTree

variable {f : ℕ → ℕ} {z : ℝ} {N n : ℕ} {u v : Node}
  {stop : Node → Bool} {leaf : Bool}

def captured (f : ℕ → ℕ) (z : ℝ) (stop : Node → Bool) (leaf : Bool) : ℕ → Node → Finset Node
  | 0, v => if leaf then {v} else ∅
  | n + 1, v =>
    if stop v then (if leaf then {v} else ∅) else
    let F := (children (admission z) v).biUnion fun p =>
      captured f z stop leaf n (child f v p)
    if leaf then F else insert v F

theorem mem_captured_zero (hu : u ∈ captured f z stop leaf 0 v) :
    leaf = true ∧ u = v := by
  cases leaf <;> simp_all [captured]

theorem mem_captured_succ (hu : u ∈ captured f z stop leaf (n + 1) v) :
    (u = v ∧ stop v = leaf) ∨ (stop v = false ∧
      ∃ p ∈ children (admission z) v, u ∈ captured f z stop leaf n (child f v p)) := by
  cases leaf <;> cases hs : stop v <;>
    simp [captured, hs] at hu ⊢ <;> exact hu

theorem captured_prefix (hu : u ∈ captured f z stop leaf n v) :
    ∃ tail : List ℕ, u.path.reverse = v.path.reverse ++ tail := by
  induction n generalizing v with
  | zero => exact ⟨[], by rw [(mem_captured_zero hu).2, List.append_nil]⟩
  | succ n ih =>
    rcases mem_captured_succ hu with ⟨rfl, _⟩ | ⟨_, p, _, hp⟩
    · exact ⟨[], (List.append_nil _).symm⟩
    obtain ⟨tail, ht⟩ := ih hp
    exact ⟨p :: tail, by simpa [child, List.append_assoc] using ht⟩

theorem captured_child_prefix {p : ℕ}
    (hu : u ∈ captured f z stop leaf n (child f v p)) :
    ∃ tail : List ℕ, u.path.reverse = v.path.reverse ++ p :: tail := by
  obtain ⟨tail, ht⟩ := captured_prefix hu
  exact ⟨tail, by simpa [child, List.append_assoc] using ht⟩

theorem captured_children_disjoint (f : ℕ → ℕ) (z : ℝ) (stop : Node → Bool)
    (leaf : Bool) (n : ℕ) (v : Node) :
    (children (admission z) v : Set ℕ).PairwiseDisjoint
      (fun p => captured f z stop leaf n (child f v p)) := by
  intro p _ q _ hne
  refine Finset.disjoint_left.mpr ?_
  intro u hu hv
  obtain ⟨_, h⟩ := captured_child_prefix hu
  obtain ⟨_, h'⟩ := captured_child_prefix hv
  exact hne (List.cons.inj (List.append_cancel_left (h.symm.trans h'))).1

theorem captured_parent_excluded (f : ℕ → ℕ) (z : ℝ) (stop : Node → Bool)
    (leaf : Bool) (n : ℕ) (v : Node) :
    v ∉ (children (admission z) v).biUnion
      (fun p => captured f z stop leaf n (child f v p)) := by
  intro hm
  obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨_, ht⟩ := captured_child_prefix h
  have h₁ := List.append_cancel_left ((List.append_nil _).trans ht)
  cases h₁

theorem mem_captured_included (hv : Included f z N v)
    (hu : u ∈ captured f z stop leaf n v) : Included f z N u := by
  induction n generalizing v with
  | zero => rwa [(mem_captured_zero hu).2]
  | succ n ih =>
    rcases mem_captured_succ hu with ⟨rfl, _⟩ | ⟨_, p, hp, hu'⟩
    · exact hv
    exact ih (.step hv hp) hu'

theorem mem_interior_not_stopped (hu : u ∈ captured f z stop false n v) :
    stop u = false := by
  induction n generalizing v with
  | zero => exact Bool.noConfusion (mem_captured_zero hu).1
  | succ n ih =>
    rcases mem_captured_succ hu with ⟨rfl, he⟩ | ⟨_, _, _, hu'⟩
    · exact he
    exact ih hu'

theorem cutSum_inside (f : ℕ → ℕ) (z : ℝ) (stop : Node → Bool)
    (F : Node → ℝ) (n : ℕ) (v : Node) :
    cutSum f (admission z) stop F 0 n v = ∑ u ∈ captured f z stop false n v, F u := by
  induction n generalizing v with
  | zero => simp [cutSum, captured]
  | succ n ih =>
    cases hs : stop v with
    | true => simp [cutSum, captured, hs]
    | false =>
      simp only [cutSum, hs, Bool.false_eq_true, ite_false, captured]
      rw [Finset.sum_insert (captured_parent_excluded f z stop false n v),
        Finset.sum_biUnion (captured_children_disjoint ..)]
      simp only [ih]

theorem cutSum_boundary (f : ℕ → ℕ) (z : ℝ) (stop : Node → Bool)
    (F : Node → ℝ) (n : ℕ) (v : Node) :
    cutSum f (admission z) stop 0 F n v = ∑ u ∈ captured f z stop true n v, F u := by
  induction n generalizing v with
  | zero => simp [cutSum, captured]
  | succ n ih =>
    cases hs : stop v with
    | true => simp [cutSum, captured, hs]
    | false =>
      simp only [cutSum, hs, Bool.false_eq_true, ite_false, captured, ite_true]
      rw [Finset.sum_biUnion (captured_children_disjoint ..)]
      simp only [ih, Pi.zero_apply, zero_add]

theorem Included.recover (hv : Included f z N v) :
    v.path.reverse.foldl (child f) (root f ⌊w z⌋₊ ⌊z⌋₊ N) = v := by
  induction hv with
  | base => rfl
  | @step v p _ _ ih =>
    change (p :: v.path).reverse.foldl (child f) _ = _
    rw [List.reverse_cons, List.foldl_append, ih]
    rfl

theorem paths_injective {F : Finset Node} (hF : ∀ v ∈ F, Included f z N v) :
    Set.InjOn (fun v : Node => v.path.reverse) (F : Set Node) := by
  intro u hu v hv huv
  have hh := (hF u hu).recover
  change u.path.reverse = v.path.reverse at huv
  rw [huv, (hF v hv).recover] at hh
  exact hh.symm

end PrimeCover.SieveTree
