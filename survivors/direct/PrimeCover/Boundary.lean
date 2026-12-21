/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Entry

@[expose] public section

/-! # The reduction to exceptional entries reached before a profitable stop

The depth is fixed in advance. It suffices to control a union of exceptional
entries by their reciprocal weights. The number and the positions of stops
need no independent bound. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace PrimeCover.SieveTree

def start (a z : ℝ) (f : ℕ → ℕ) := root f ⌊w z⌋₊ ⌊z⌋₊ (lengthAt a z)
def halt (K : ℕ) (z : ℝ) (e : Node → Bool) (v : Node) : Bool :=
  e v || decide (residual z v ≤ K)
def terminal (K : ℕ) (a z : ℝ) (f : ℕ → ℕ) (e : Node → Bool) : Finset Node :=
  captured f z (halt K z e) true ((start a z f).available.card + 1) (start a z f)
def entries (K : ℕ) (a z : ℝ) (f : ℕ → ℕ) (e : Node → Bool) : Finset Node :=
  (terminal K a z f e).filter fun v => e v = false

variable {f : ℕ → ℕ} {a z : ℝ} {e : Node → Bool} {N K n : ℕ} {v u : Node}

private theorem stopped_or_entry (hv : Included f z N v)
    (hn : v.available.card < n)
    (hstart : residual z v ≤ K → Entry f z N K v)
    (hu : u ∈ captured f z (halt K z e) true n v) (he : e u = false) :
    Entry f z N K u := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    rcases mem_captured_succ hu with ⟨rfl, ht⟩ | ⟨ht, p, hp, ht'⟩
    · apply hstart
      simpa [halt, he] using ht
    · have hg : (K : ℝ) < residual z v := by
        have h : ¬ residual z v ≤ K := fun le => by simp [halt, le] at ht
        exact lt_of_not_ge h
      exact ih (hv.step hp) ((available_lt f _ hp).trans_le (Nat.lt_succ_iff.mp hn))
        (fun hh => ⟨v, p, hv, hp, hg, hh, rfl⟩) ht'

theorem is_entry (hz : LargeAt K z) (hu : u ∈ entries K a z f e) :
    Entry f z (lengthAt a z) K u := by
  obtain ⟨hm, he⟩ := mem_filter.mp hu
  refine stopped_or_entry Included.base (Nat.lt_succ_self _) ?_ hm he
  intro h
  have hB : 0 < B z := div_pos (Real.log_pos hz.one_lt) (Real.log_pos hz.one_lt_w)
  rw [residual_root] at h
  linarith [hz.room]

def discrepancy (a z : ℝ) (f : ℕ → ℕ) (v : Node) (m : ℕ) : ℝ :=
  |depthTotal f (admission z) raw m v -
    sieveMass a z v * harmonic f (admission z) m v|

def Exceptional (K : ℕ) (a z ε : ℝ) (f : ℕ → ℕ) (v : Node) : Prop :=
  ∃ m : ℕ, m ≤ K+1 ∧ ε * sieveMass a z v < discrepancy a z f v m

def reciprocalMass (F : Finset Node) : ℝ := ∑ v ∈ F, 1 / (v.path.prod : ℝ)

def Profitable (K : ℕ) (a z : ℝ) (f : ℕ → ℕ) (e : Node → Bool) : Prop :=
  (∀ u, e u → Even u.path.length) ∧
  0 ≤ ∑ u ∈ terminal K a z f e, earlyGain f (admission z) (sieveMass a z) e u

/-- The paper's remaining statistical assertion, after the interior
and the numerical constants in the assembly have been removed. -/
def BoundaryControl : Prop :=
  ∀ a : ℝ, 2 ≤ a → ∀ᶠ K : ℕ in atTop, ∀ ε τ : ℝ, 0 < ε → 0 < τ →
    ∀ᶠ z : ℝ in atTop, ∀ f : ℕ → ℕ, ∃ e : Node → Bool,
      Profitable K a z f e ∧
      reciprocalMass ((entries K a z f e).filter (Exceptional K a z ε f)) ≤ τ / B z ^ 2

theorem regular_depth_cost {ε : ℝ} (h : ¬ Exceptional K a z ε f v) :
    depthLoss f (admission z) (sieveMass a z) (K + 1) v ≤
      (((K : ℝ) + 2) * ε) * sieveMass a z v := by
  have hi : ∀ m ∈ Finset.range (K + 1 + 1), discrepancy a z f v m ≤ ε * sieveMass a z v :=
    fun m hm => le_of_not_gt (fun hg => h ⟨m, Nat.lt_succ_iff.mp (mem_range.mp hm), hg⟩)
  unfold depthLoss
  simp only [sieveMass, depthTotal_mass]
  refine (sum_le_sum hi).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_rfl

private theorem assembly_cost {C D c : ℝ} (hC : 0 < C)
    {F : Finset Node} {g : Node → ℝ}
    (hm : reciprocalMass F ≤ D / B z ^ 2)
    (hb : ∀ u ∈ F, g u ≤ C * sieveMass a z u)
    (he : C * D ≤ c) :
    (∑ u ∈ F, g u) ≤ c * (lengthAt a z : ℝ) * V₀ z / B z ^ 2 := by
  have hV := V₀_pos z
  calc
    _ ≤ ∑ u ∈ F, C * sieveMass a z u := sum_le_sum hb
    _ = C * ((lengthAt a z : ℝ) * V₀ z) * reciprocalMass F := by
      rw [reciprocalMass, mul_sum]
      apply sum_congr rfl
      intro u _
      unfold sieveMass mass
      ring
    _ ≤ C * ((lengthAt a z : ℝ) * V₀ z) * (D / B z ^ 2) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = C * D * ((lengthAt a z : ℝ) * V₀ z / B z ^ 2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right he (by positivity :
      0 ≤ (lengthAt a z : ℝ) * V₀ z / B z ^ 2)).trans_eq (by ring)

theorem cutEstimates_of_boundary (hs : Interior.InputSieve) (ht : Interior.InputTail)
    (hboundary : BoundaryControl) {c : ℝ} (hc : 0 < c) : CutEstimates c := by
  intro a ha
  obtain ⟨K, hK, hex, hmass, hinside⟩ := (show ∀ᶠ K : ℕ in atTop, _ from
    (hboundary a ha).and ((exceptional_cost hs a).and
      ((Interior.entry_mass ht).and (Interior.interior_cost hs ht a c hc)))).exists
  obtain ⟨D, hd, hdZ⟩ := hex
  obtain ⟨H, hh, hhZ⟩ := hmass
  let ε := c / (((K : ℝ) + 2) * H)
  let τ := c / D
  have heps : 0 < ε := by unfold ε; positivity
  have htau : 0 < τ := div_pos hc hd
  refine ⟨K, ?_⟩
  filter_upwards [eventually_LargeAt K, hK ε τ heps htau, hdZ, hhZ, hinside]
      with z hz hselect hbad hentries hi
  intro f
  obtain ⟨e, ⟨he, hgain⟩, htiny⟩ := hselect f
  let F := entries K a z f e
  let bad := Exceptional K a z ε f
  let good : Node → Bool := fun v => decide (v ∈ F ∧ ¬bad v)
  let n := (start a z f).available.card + 1
  have hnt : ∀ v ∈ F, Entry f z (lengthAt a z) K v := fun _ h => is_entry hz h
  have heq (v : Node) : good v = true ↔ v ∈ F ∧ ¬bad v := decide_eq_true_iff
  have hcg : ∀ v, good v → Included f z (lengthAt a z) v ∧ residual z v ≤ K := by
    intro v hv
    have hv' := hnt v ((heq v).mp hv).1
    exact ⟨hv'.included, (hv'.range hz).2⟩
  refine ⟨halt K z e, e, good, n, he, hcg, ?_, ?_, ?_, ?_⟩
  · rw [cutSum_boundary]
    exact hgain
  · exact hi f _ n (by intro u _ hr; simp [halt, hr])
  · rw [cutSum_boundary]
    let g := goodCost f (admission z) (sieveMass a z) e good (fun _ => K + 1)
    have hsub : F ⊆ terminal K a z f e := filter_subset _ _
    have hsum : (∑ u ∈ terminal K a z f e, g u) = ∑ u ∈ F, g u := by
      symm
      refine sum_subset hsub (fun v hv hne => ?_)
      have hearly : e v = true := by
        by_contra! h
        exact hne (mem_filter.mpr ⟨hv, by simpa using h⟩)
      simp [g, goodCost, hearly]
    change ∑ u ∈ terminal K a z f e, g u ≤ _
    rw [hsum]
    have hmf : reciprocalMass F ≤ H / B z ^ 2 := hentries f (lengthAt a z) F (by
      intro u hu
      exact ⟨(hnt u hu).included, (hnt u hu).range hz⟩)
    refine assembly_cost (C := ((K : ℝ) + 2) * ε) (by positivity) hmf ?_ ?_
    · intro u hu
      have hn : e u = false := (mem_filter.mp hu).2
      simp only [g, goodCost, hn, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i h
        exact regular_depth_cost ((heq u).mp h).2
      · exact mul_nonneg (by positivity) (mass_nonneg a z u)
    · unfold ε
      have hp : 0 < (K : ℝ) + 2 := by positivity
      exact le_of_eq (by field_simp)
  · rw [cutSum_boundary]
    let g := badCost f (admission z) (sieveMass a z) e good
    have hsub : F.filter bad ⊆ terminal K a z f e :=
      (filter_subset _ _).trans (filter_subset _ _)
    have hsum : (∑ u ∈ terminal K a z f e, g u) = ∑ u ∈ F.filter bad, g u := by
      symm
      refine sum_subset hsub (fun v hv hne => ?_)
      cases h : e v with
      | true => simp [g, badCost, h]
      | false =>
        have hv' : v ∈ F := mem_filter.mpr ⟨hv, h⟩
        have hg : good v = true := (heq v).mpr ⟨hv', fun h' => hne (mem_filter.mpr ⟨hv', h'⟩)⟩
        simp [g, badCost, h, hg]
    change ∑ u ∈ terminal K a z f e, g u ≤ _
    rw [hsum]
    refine assembly_cost hd htiny ?_ (by unfold τ; exact le_of_eq (by field_simp))
    intro u hu
    obtain ⟨hu', hu''⟩ := mem_filter.mp hu
    have hn : e u = false := (mem_filter.mp hu').2
    have hg : good u ≠ true := fun h => ((heq u).mp h).2 hu''
    simpa only [g, badCost, hn, hg, Bool.false_eq_true, ↓reduceIte] using
      (hbad f u (hnt u hu'))

end PrimeCover.SieveTree
