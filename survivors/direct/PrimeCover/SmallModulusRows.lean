/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusAdjoin

@[expose] public section

/-! # Arithmetic comparison from counts on each fixed unit pattern

The set M is the set of allowed integers in the vertical interval,
with the coprimality restriction already imposed. Each carries mass X.
The outer average is uniform over a nonempty finite set of unit patterns.
Classes at the primes dividing H are integrated independently using
the previous module.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open NullModel LargeModulus

variable {Ω : Type} {W : Finset Ω} {M : Finset ℤ} {X : ℝ}
  {c : Ω → ℤ → ℕ → ℕ} {B E U V P I S : Finset ℕ} {N d n m h : ℕ} {ζ : ℝ}

def rows (W : Finset Ω) (M : Finset ℤ) (c : Ω → ℤ → ℕ → ℕ) (hX : 0 ≤ X) : Law :=
  Law.finite (W ×ˢ M) (fun _ => X / W.card)
    (fun _ _ => div_nonneg hX (Nat.cast_nonneg _))
    (fun r => (c r.1 r.2, c r.1 r.2))

def rowAmount (M : Finset ℤ) (c : ℤ → ℕ → ℕ) (X : ℝ)
    (B D Q : Finset ℕ) (r : ℕ → ℕ) :=
  X * ((M.filter fun t => cylinder B D Q r (c t, c t)).card:ℝ)

theorem rows_prob (hX : 0 ≤ X) (B D Q : Finset ℕ) (r : ℕ → ℕ) :
    (rows W M c hX).prob (cylinder B D Q r) =
      (∑ a ∈ W, rowAmount M (c a) X B D Q r) / W.card := by
  simp only [rows, Law.prob, Law.finite]
  rw [sum_product]
  conv_rhs => rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum, sum_boole, rowAmount]
  ring

/-- Explicit sparse count bounds. Class values are canonical residues
at all tested large primes, so the numerical bounds need only be checked
for canonical prescriptions. -/
structure Counts (W : Finset Ω) (M : Finset ℤ) (c : Ω → ℤ → ℕ → ℕ) (X : ℝ)
    (B P : Finset ℕ) (N d n : ℕ) (lo hi : ℝ) : Prop where
  nonempty : W.Nonempty
  canonical : ∀ a ∈ W, ∀ t ∈ M, ∀ p ∈ P, c a t p < p
  bounds : ∀ a ∈ W, ∀ D ⊆ range N, D.card ≤ d → ∀ Q ⊆ P, Q.card ≤ n →
    ∀ r : ℕ → ℕ, (∀ i ∈ Q, r i < i) →
      lo * (avoidance B D / modulusProd Q) ≤ rowAmount M (c a) X B D Q r ∧
      rowAmount M (c a) X B D Q r ≤ hi * (avoidance B D / modulusProd Q)

theorem Counts.compares {L R : ℝ} {B₁ : Finset ℕ}
    (hc : Counts W M c X B P N d n L R)
    (hX : 0 ≤ X) (hb : ∀ i ∈ B, i.Prime) (he : ∀ i ∈ E, i.Prime) (hp : P ⊆ E)
    (hb₁ : ∀ i ∈ B₁, i.Prime) (hsub : B ⊆ B₁) :
    Compares B N P d n (rows W M c hX) (Law.uniform B₁ E) 1 R ∧
    Compares B N P d n (Law.uniform B₁ E) (rows W M c hX) L 1 := by
  have hcard : (0:ℝ) < W.card := Nat.cast_pos.mpr (card_pos.mpr hc.nonempty)
  have both (D : Finset ℕ) (hd : D ⊆ range N) (hd' : D.card ≤ d)
      (Q : Finset ℕ) (hq : Q ⊆ P) (hq' : Q.card ≤ n) (r : ℕ → ℕ) :
      L * (Law.uniform B₁ E).prob (cylinder B D Q r) ≤
        (rows W M c hX).prob (cylinder B D Q r) ∧
      (rows W M c hX).prob (cylinder B D Q r) ≤
        R * (Law.uniform B₁ E).prob (cylinder B D Q r) := by
    have hre : (Law.uniform B₁ E).prob (cylinder B D Q r) =
        (Law.uniform B E).prob (cylinder B D Q r) := by
      let G := fun a => mean E (fun b => if cylinder B D Q r (a,b) then 1 else 0)
      refine mean_restrict hb₁ hsub G ?_
      intro a b hab
      unfold G
      congr 1
      funext y
      have heq : cylinder B D Q r (a,y) ↔ cylinder B D Q r (b,y) := by
        refine and_congr_left fun _ => forall_congr' fun j =>
          forall_congr' fun _ => forall_congr' fun p => forall_congr' fun hp => ?_
        exact by change (a p ≠ j % p) ↔ (b p ≠ j % p); rw [hab p hp]
      simp only [heq]
    rw [hre, rows_prob hX]
    by_cases hr : ∀ i ∈ Q, r i < i
    · rw [uniform_cylinder hb he (hq.trans hp) hr,
        le_div_iff₀ hcard, div_le_iff₀ hcard]
      have hs := fun a ha => hc.bounds a ha D hd hd' Q hq hq' r hr
      constructor
      · rw [mul_comm _ (W.card:ℝ), ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun a ha => (hs a ha).1
      · rw [mul_comm _ (W.card:ℝ), ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun a ha => (hs a ha).2
    · have hz (a) (ha : a ∈ W) : rowAmount M (c a) X B D Q r = 0 := by
        have heq : (M.filter fun t => cylinder B D Q r (c a t,c a t)) = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
          obtain ⟨ht,heq⟩ := mem_filter.mp ht
          exact hr fun i hi => (heq.2 i hi) ▸ (hc.canonical a ha t ht i (hq hi))
        rw [rowAmount, heq]
        simp
      rw [uniform_invalid B E D (hq.trans hp) hr, sum_eq_zero hz]
      simp
  constructor
  · intro D hd hd' Q hq hq' r
    rw [one_mul]
    exact (both D hd hd' Q hq hq' r).2
  · intro D hd hd' Q hq hq' r
    rw [one_mul]
    exact (both D hd hd' Q hq hq' r).1

theorem Counts.basic (hc : Counts W M c X (B \ U) (I \ V) N 2 (2*m) (1-ζ) (1+ζ))
    (hX : 0 ≤ X) (hb : ∀ i ∈ B, i.Prime) (he : ∀ i ∈ E, i.Prime)
    (hu : U ⊆ B) (hv : V ⊆ E) (hi : I ⊆ E) :
    BasicOK B E I N m ζ ((rows W M c hX).adjoin U V) := by
  obtain ⟨h₁,h₂⟩ := hc.compares hX (fun i hh => hb i (sdiff_subset hh))
    he (sdiff_subset.trans hi) hb sdiff_subset
  refine ⟨h₁.adjoin_upper hb he hu hv, ?_⟩
  intro D hd hd' Q hq hq' r
  exact h₂.adjoin_lower hb he hu hv D hd (by omega) Q hq (by omega) r

theorem Counts.pin (hc : Counts W M c X ∅ ((S ∪ I) \ V) N h (h*m) 0 2)
    (hX : 0 ≤ X) (he : ∀ i ∈ E, i.Prime) (hv : V ⊆ E) (hi : I ⊆ E) (hs : S ⊆ E) :
    PinOK E S I N m h ((rows W M c hX).adjoin ∅ V) := by
  have hb : ∀ i ∈ (∅:Finset ℕ), i.Prime := by simp
  have hu : ∅ ⊆ (∅:Finset ℕ) := Subset.refl _
  have hh := (hc.compares hX hb he (sdiff_subset.trans (union_subset hs hi)) hb hu).1
  have hh' : Compares (∅ \ (∅:Finset ℕ)) N ((S ∪ I) \ V) h (h*m)
      (rows W M c hX) (Law.uniform ∅ E) 1 2 := by simpa using hh
  exact hh'.adjoin_upper hb he hu hv

end SmallModulus

end PrimeCover.Sampling
