/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusPattern
public import PrimeCover.SmallModulusScale

@[expose] public section

/-! # The per-test input at small modulus

The basic test needs the small primes and the primes selected by I.
The pinned test has no small-prime mask, so only the pin and I are
observed there. In either case split the observed primes at divisibility
by H. The regular primes are handled by the progression estimate, and
the remaining ones contribute independent, uniformly integrated hits.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open NullModel LargeModulus SieveTree SieveTree.Frozen

variable {d : Bin} {K M N m : ℕ} {E S I B : Finset ℕ} {F : Finset (Finset ℕ)}
  {z ξ ε ζ A C l r : ℝ}

theorem basic_local {p : ℕ} {x : Classes}
    (hg : test B F ∅ N (w z) ε (V₀ z) (d.input p) I)
    (hb : ∀ i ∈ B, x.1 i = d.input p i) (hi : ∀ i ∈ I, x.2 i = d.input p i) :
    basicEvent B F I N z ε x := by
  have hA : positions B N x.1 = positions B N (d.input p) := by
    ext j
    rw [positions,positions,mem_filter,mem_filter]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun h => by rw [hb i h]
  rw [basicEvent,basicValue,hA,estimator_local F ∅ I _ x.2 (d.input p) _
    (by simpa using hi)]
  simpa only [ite_true] using hg.2

theorem pinned_local {p : ℕ} {x : Classes} (hne : S ≠ ∅)
    (hg : test B F S N (w z) ε (V₀ z) (d.input p) I)
    (hi : ∀ i ∈ S ∪ I, x.2 i = d.input p i) : pinEvent F S I N z ε x := by
  rw [pinEvent,pinValue,pinLevel,estimator_local F S I _ x.2 (d.input p) _ hi]
  simpa only [ite_eq_right hne] using hg.2

theorem input_of_fibres (hw : 1 ≤ w z) (hζ : ζ ≤ 1) (hh : 0 < d.H)
    (hl : l < r) (hyl : (d.H:ℝ) ≤ r-l) (hyc : ξ * w z ^ C ≤ r-l)
    (hs : SiftRegime K M C ξ ζ z) (hf : Fibres d z l r A)
    (hmem : ∀ p ∈ d.P, d.m p ∈ intervalUnits d.H l r)
    (hel : d.Eligible (LargeModulus.small z ∪ E)) (hr : Ready z K N m E F)
    (_hm : m ≤ K+1) (hS : S ∈ pins F)
    (hsize : ∀ I ⊆ E, (I.card:ℝ) ≤ w z ^ (7 / 8 : ℝ) →
      modulusProd (LargeModulus.small z ∪ (S ∪ I)) ≤ LargeModulus.scale z ^ 2) :
    Input d E F S N K M z ε ζ A := by
  let B := LargeModulus.small z
  have hb : ∀ i ∈ B, i.Prime := small_prime
  have he : ∀ i ∈ E, i.Prime := fun i hi => (hr.band i hi).1
  have hdis : Disjoint B E := small_disjoint hw (fun i hi => (hr.band i hi).2.1)
  have hX := (weight_pos hh (sub_pos.mpr hl)).le
  have hsub := pin_subset hr.subset hS
  unfold Input
  split
  next h =>
    subst S
    intro I hI hvalid
    have hscale : modulusProd (B ∪ I) ≤ LargeModulus.scale z ^ 2 := by
      simpa only [empty_union] using hsize I hI hvalid
    let U := singular d.H B
    let V := singular d.H I
    have hE : d.Eligible (B ∪ I) := fun i hi =>
      hel i (union_subset_union (Subset.refl B) hI hi)
    have hi : ∀ i ∈ I, i.Prime := fun i hh => he i (hI hh)
    obtain ⟨b,hb₀,hbound⟩ := model_bound hf hh hmem hE (Disjoint.mono_right hI hdis) hscale
      hX (basicEvent B F I N z ε) (fun p => test B F ∅ N (w z) ε (V₀ z) (d.input p) I)
      (fun _ _ hg _ ha hi => basic_local hg ha hi)
    refine ⟨_,hbound,?_⟩
    have hcB : ∀ i ∈ B \ U, d.H.Coprime i := fun _ h => regular_coprime hb h
    have hcI : ∀ i ∈ I \ V, d.H.Coprime i := fun _ h => regular_coprime hi h
    have hprog := hs d.H l r (B \ U) (I \ V) 2 (2*(K+1)) hh hl hyl hyc
      sdiff_subset hcB (fun i h => hr.band i (hI (sdiff_subset h))) hcI
      (fun _ _ => le_rfl) (Nat.le_add_right _ _)
    have hc := hprog.counts (units_nonempty hb₀)
      (fun i h => ⟨hb i (sdiff_subset h),hcB i h⟩)
      (fun i h => ⟨hi i (sdiff_subset h),hcI i h⟩) (offset d) N
    exact hc.basic hX hb he (singular_sub _ _) ((singular_sub _ _).trans hI) hI
  next hne =>
    intro I hI hvalid
    let P := S ∪ I
    let V := singular d.H P
    have hp : P ⊆ E := union_subset hsub hI
    have hE : d.Eligible (∅ ∪ P) :=
      fun i hi => hel i (union_subset_union (empty_subset B) hp hi)
    have hpr : ∀ i ∈ P, i.Prime := fun i h => he i (hp h)
    have hscale : modulusProd (∅ ∪ P) ≤ LargeModulus.scale z ^ 2 := by
      rw [empty_union]
      refine le_trans ?_ (hsize I hI hvalid)
      refine prod_le_prod_of_subset_of_one_le₀ subset_union_right
        (fun i _ => Nat.cast_nonneg _) ?_
      intro i hi hn
      have h := hb i ((mem_union.mp hi).resolve_right hn)
      exact_mod_cast h.one_lt.le
    obtain ⟨b,hb₀,hbound⟩ := model_bound hf hh hmem hE (disjoint_empty_left _) hscale
      hX (pinEvent F S I N z ε)
        (fun p => test B F S N (w z) ε (V₀ z) (d.input p) I)
        (fun _ _ hg _ _ hi => pinned_local hne hg hi)
    rw [show singular d.H ∅ = ∅ by simp [singular]] at hbound
    refine ⟨_,hbound,?_⟩
    have hcP : ∀ i ∈ P \ V, d.H.Coprime i := fun _ h => regular_coprime hpr h
    have hprog := hs d.H l r ∅ (P \ V) (16*(M+1)) (16*(M+1)*(K+1)) hh hl hyl hyc
      (empty_subset _) (by simp) (fun i h => hr.band i (hp (sdiff_subset h))) hcP
      (by simp) (Nat.le_add_left _ _)
    have hc := (hprog.pin hζ).counts (H := d.H) (units_nonempty hb₀) (by simp)
      (fun i h => ⟨hpr i (sdiff_subset h),hcP i h⟩) (offset d) N
    exact hc.pin hX he ((singular_sub _ _).trans hp) hI hsub

end SmallModulus

end PrimeCover.Sampling
