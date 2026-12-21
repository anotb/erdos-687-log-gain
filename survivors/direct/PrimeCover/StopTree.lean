/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Capture

@[expose] public section

/-! # Prefix-free stops in the actual cut

If all words of a prefix-free family of even admitted paths have final
gap above K, the cut reaches every one of them. This allows an inequality
summed over *all* stopped words to be used on the cut without discarding
any positive terms.
-/
noncomputable section
open Finset
open scoped Classical
namespace PrimeCover.SieveTree.Stops
open Frozen Interior Boxes

def select (E : Box) (u : Node) : Bool := decide (u.path.reverse ∈ E)

structure Above (K : ℕ) (z : ℝ) (E : Box) : Prop where
  admitted : E ⊆ admissible z
  prefix_free : ∀ ps ∈ E, ∀ qs ∈ E, ∀ rs : Word, qs = ps ++ rs → ps = qs
  even : ∀ ps ∈ E, Even ps.length
  large : ∀ ps ∈ E, (K : ℝ) < wordGap z ps

variable {K n N : ℕ} {a z : ℝ} {f : ℕ → ℕ} {u v : Node} {E : Box} {ps : Word}

@[simp] theorem select_iff (E : Box) (u : Node) :
    select E u = true ↔ u.path.reverse ∈ E := by simp [select]

private theorem reaches (hz : LargeAt K z) (h : Above K z E)
    (hv : Included f z N v) (hs : ps ∈ History.support z v)
    (he : v.path.reverse ++ ps ∈ E) (hn : v.available.card < n) :
    (K : ℝ) < residual z v ∧
      ps.foldl (child f) v ∈ captured f z (halt K z (select E)) true n v := by
  induction ps generalizing v n with
  | nil =>
    rw [List.append_nil] at he
    have hlarge := h.large _ he
    rw [wordGap_path] at hlarge
    refine ⟨hlarge, ?_⟩
    cases n with
    | zero => simp [captured]
    | succ n => simp [captured, halt, select, he]
  | cons p ps ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hp := (History.mem_referencePrefixes.mp hs).2.1 p (List.mem_cons_self ..)
      have hs0 := hv.safe hz
      have hp₀ := hs0.prime_pos hz.one_lt_w hp
      obtain ⟨hc, htail⟩ := (History.mem_support_cons f hz.ref_pos hs0.prod_pos hp₀).mp hs
      have he' : (child f v p).path.reverse ++ ps ∈ E := by
        simpa only [child, List.reverse_cons, List.append_assoc, List.singleton_append] using he
      obtain ⟨hcK, hcap⟩ := ih (hv.step hc) htail he'
        ((available_lt f _ hc).trans_le (Nat.lt_succ_iff.mp hn))
      rw [residual_child f hz.ref_pos hs0.prod_pos hp₀] at hcK
      have hk : (K : ℝ) < residual z v := by linarith [hs0.exponent_gt hz.one_lt_w hp]
      have hnot : v.path.reverse ∉ E := by
        intro hx
        have hlen := congrArg List.length (h.prefix_free _ hx _ he _ rfl)
        simp only [List.length_append, List.length_cons] at hlen
        omega
      have hf : halt K z (select E) v = false := by simp [halt, select, hnot, hk.not_ge]
      refine ⟨hk, ?_⟩
      simp only [captured, hf, Bool.false_eq_true, ite_false, ite_true, List.foldl_cons]
      exact mem_biUnion.mpr ⟨p, hc, hcap⟩

theorem Above.words (h : Above K z E) (hz : LargeAt K z) (a : ℝ) (f : ℕ → ℕ) :
    earlyStops K a z f (select E) = E.image (restore f z (lengthAt a z)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨ht, he⟩ := mem_filter.mp hv
    exact mem_image.mpr ⟨v.path.reverse, (select_iff _ _).mp he,
      (mem_captured_included Included.base ht).recover⟩
  · intro hm
    obtain ⟨ps, hp, rfl⟩ := mem_image.mp hm
    have hs : ps ∈ History.support z (start a z f) := by
      rw [start, History.support, residual_root, root_available_eq]
      simp only [History.side, root, List.length_nil]
      exact h.admitted hp
    refine mem_filter.mpr ⟨?_, (select_iff ..).mpr (by simpa only [restore_path,
      List.reverse_reverse] using hp)⟩
    exact (reaches hz h Included.base hs (by simpa only [start, root, List.reverse_nil,
      List.nil_append] using hp) (Nat.lt_succ_self _)).2

theorem Above.profitable (h : Above K z E) (hz : LargeAt K z)
    (hc : 0 ≤ ∑ ps ∈ E,
      (count f (restore f z (lengthAt a z) ps) -
       reference f (admission z) (sieveMass a z) (restore f z (lengthAt a z) ps))) :
    Profitable K a z f (select E) := by
  refine ⟨fun u hu => ?_, ?_⟩
  · simpa only [List.length_reverse] using h.even _ ((select_iff ..).mp hu)
  · let gain := fun v => count f v - reference f (admission z) (sieveMass a z) v
    change 0 ≤ ∑ u ∈ terminal K a z f (select E), if select E u then gain u else 0
    rw [← sum_filter]
    change 0 ≤ ∑ u ∈ earlyStops K a z f (select E), gain u
    have hi : Set.InjOn (restore f z (lengthAt a z)) E := by
      intro x _ y _ hxy
      simpa only [restore_path, List.reverse_reverse] using
        congrArg (fun u : Node => u.path.reverse) hxy
    rw [h.words hz, sum_image hi]
    exact hc

end PrimeCover.SieveTree.Stops
