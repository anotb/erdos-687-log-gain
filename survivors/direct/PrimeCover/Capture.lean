/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Tags
public import PrimeCover.FrozenBoxCut

@[expose] public section

/-! # A visit and a correctly identified tag exclude a word from the trace

A visit is tested before any entry, selection of a rational or signal test.
It suffices that its witness give some early prefix. No count of the
number of prefixes or of their possible alignments is charged to a word.
-/
noncomputable section
open Finset
open scoped Classical
namespace PrimeCover.SieveTree.Boxes
open Frozen

variable {K n : ℕ} {z a σ θ δ ξ C : ℝ} {f : ℕ → ℕ} {e : Node → Bool}
  {u v : Node} {ps pre rest : Word} {I : Finset Box} {L : Box → Finset Candidate}

private theorem no_early (hu : u ∈ captured f z (halt K z e) true n v)
    (he : e u = false) (h : u.path.reverse = v.path.reverse ++ (pre ++ rest)) :
    e (pre.foldl (child f) v) = false := by
  induction n generalizing pre v with
  | zero =>
    obtain rfl := (mem_captured_zero hu).2
    have hnil := List.append_cancel_left ((List.append_nil _).trans h)
    rw [(List.append_eq_nil_iff.mp hnil.symm).1]
    exact he
  | succ n ih =>
    rcases mem_captured_succ hu with ⟨rfl, _⟩ | ⟨ht, p, _, hp⟩
    · have hnil := List.append_cancel_left ((List.append_nil _).trans h)
      rw [(List.append_eq_nil_iff.mp hnil.symm).1]
      exact he
    cases pre with
    | nil =>
      have hv : e v = false := by
        cases hx : e v
        · rfl
        · simp [halt, hx] at ht
      exact hv
    | cons r rs =>
      obtain ⟨tail, htail⟩ := captured_child_prefix hp
      have hr := (List.cons.inj (List.append_cancel_left (htail.symm.trans h))).1
      subst r
      rw [List.foldl_cons]
      exact ih hp (by simpa [child, List.append_assoc] using h)

theorem trace_no_prefix (h : ps ∈ trace K a z f e) (hs : ps = pre ++ rest) :
    e (restore f z (lengthAt a z) pre) = false := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp h
  obtain ⟨hm, he⟩ := mem_filter.mp hu
  exact no_early (rest := rest) hm he (by simpa [start, root] using hs)

structure Visit (K : ℕ) (a z C : ℝ) (f : ℕ → ℕ) (e : Node → Bool)
    (I : Finset Box) (L : Box → Finset Candidate) where
  good : Word → Prop
  search : ∀ U ∈ I, Search U (L U)
  aligns : ∀ U, ∀ hU : U ∈ I, ∀ ps ∈ U, ∀ v ∈ L U, witness a z C f v ps →
    ∀ j ∈ (search U hU).J, ps ∈ (search U hU).align v j
  stop : ∀ U, ∀ hU : U ∈ I, ∀ ps ∈ U, good ps → ∀ v ∈ L U, witness a z C f v ps →
    (search U hU).identified v ps →
    ∃ pre rest, ps = pre ++ rest ∧ e (restore f z (lengthAt a z) pre) = true

namespace Visit
variable (V : Visit K a z C f e I L)

def lossAt (U : Box) := if h : U ∈ I then (V.search U h).unidentified else ∅

def missed : Box := (trace K a z f e).filter fun ps => ¬ V.good ps

theorem split :
    trace K a z f e ∩ I.biUnion (fun U => U.filter (hard a z C f (L U))) ⊆
      V.missed ∪ I.biUnion V.lossAt := by
  intro ps hp
  obtain ⟨ht, hm⟩ := mem_inter.mp hp
  by_cases h : V.good ps
  · obtain ⟨U, hu, hmem⟩ := mem_biUnion.mp hm
    obtain ⟨hp, v, hv, hw⟩ := mem_filter.mp hmem
    refine mem_union_right _ (mem_biUnion.mpr ⟨U, hu, ?_⟩)
    rw [lossAt, dite_eq_left hu]
    refine mem_filter.mpr ⟨hp, v, hv, V.aligns U hu ps hp v hv hw, ?_⟩
    intro hid
    obtain ⟨pre, rest, heq, he⟩ := V.stop U hu ps hp h v hv hw hid
    exact Bool.false_ne_true ((trace_no_prefix ht heq).symm.trans he)
  · exact mem_union_left _ (mem_filter.mpr ⟨ht, h⟩)

theorem unstopped {M : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hmass : ∑ U ∈ I, volume U ≤ M / B z ^ 2)
    (hmiss : volume V.missed ≤ (σ / 2) / B z ^ 2)
    (hloss : ∀ U, ∀ hU : U ∈ I, (V.search U hU).loss ≤ σ / (2 * M)) :
    volume (trace K a z f e ∩ I.biUnion (fun U =>
      U.filter (hard a z C f (L U)))) ≤ σ / B z ^ 2 := by
  have he : volume (I.biUnion V.lossAt) ≤ σ / (2 * M) * (M / B z ^ 2) := by
    refine (union_bound _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hmass (by positivity)))
    rw [mul_sum]
    refine sum_le_sum fun U hu => ?_
    rw [lossAt, dite_eq_left hu]
    exact (V.search U hu).unidentified_bound.trans
      (mul_le_mul_of_nonneg_right (hloss U hu) (volume_nonneg U))
  refine (mono V.split).trans ((union_le _ _).trans ((add_le_add hmiss he).trans_eq ?_))
  rw [← mul_div_assoc, div_mul_eq_mul_div, mul_div_mul_right _ _ hM.ne']
  ring

end Visit
end PrimeCover.SieveTree.Boxes
