/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusRectangles
public import PrimeCover.NullModelSignal

@[expose] public section

/-! # The pattern law on arbitrary observed sets

A valid sample sees exactly the small-prime classes, the pin and the
selected classes. Complete all the unused coordinates with independent
uniform draws. This allows us to average in the original null model, with
the same denominator for every sample, even though each sieve estimate
involves only the much smaller product of the observed primes.
-/
noncomputable section
open Finset
namespace PrimeCover.LargeModulus
open Sampling Sampling.NullModel
open scoped Classical

variable {U T E B I S : Finset ℕ} {F : Finset (Finset ℕ)}
  {w ε v : ℝ} {N : ℕ}

def mean (U : Finset ℕ) (G : (ℕ → ℕ) → ℝ) : ℝ :=
  (∑ x ∈ draws U, G (extend U x)) / modulusProd U

theorem draws_card (U : Finset ℕ) : ((draws U).card : ℝ) = modulusProd U := by
  rw [draws, Fintype.card_piFinset, Nat.cast_prod]
  simp_rw [card_range]
  exact prod_attach U (fun i => (i : ℝ))

theorem modulus_pos (hU : ∀ i ∈ U, i.Prime) : 0 < modulusProd U :=
  prod_pos fun i hi => Nat.cast_pos.mpr (hU i hi).pos

def refresh (T : Finset ℕ) (x y : ℕ → ℕ) (i : ℕ) := if i ∈ T then y i else x i

theorem mean_refresh (hU : ∀ i ∈ U, i.Prime) (hT : T ⊆ U) (G : (ℕ → ℕ) → ℝ) :
    mean U G = mean U (fun x => mean T (fun y => G (refresh T x y))) := by
  let V := draws U ×ˢ draws T
  let swap := fun z : Assignment U × Assignment T =>
    ((fun i : U => refresh T (extend U z.1) (extend T z.2) i.val),
      (fun i : T => z.1 ⟨i.val,hT i.property⟩))
  have hs (z) (hz : z ∈ V) : swap z ∈ V := by
    obtain ⟨hx, hy⟩ := mem_product.mp hz
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
      Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hx ⟨i.val,hT i.property⟩⟩
    by_cases hi : i.val ∈ T
    · simpa [swap, refresh, extend, hi] using Fintype.mem_piFinset.mp hy ⟨i.val,hi⟩
    · simpa [swap, refresh, extend, hi, i.property] using Fintype.mem_piFinset.mp hx i
  have hi (z) (_ : z ∈ V) : swap (swap z) = z := by
    ext i
    · by_cases h : i.val ∈ T <;> simp [swap, refresh, extend, h, i.property]
    · simp [swap, refresh, extend, i.property]
  have he : (∑ z ∈ V, G (refresh T (extend U z.1) (extend T z.2))) =
      ∑ z ∈ V, G (extend U z.1) := by
    refine sum_nbij' swap swap hs hs hi hi fun z _ => congrArg G ?_
    funext i
    by_cases h : i ∈ U
    · simp [swap, extend, h]
    · have ht : i ∉ T := fun ha => h (hT ha)
      simp [refresh, extend, ht, h]
  unfold V at he
  rw [sum_product, sum_product] at he
  simp only [sum_const, nsmul_eq_mul, draws_card, ← mul_sum] at he
  unfold mean
  congr 1
  have hpos := modulus_pos (fun i hi => hU i (hT hi))
  simp only [div_eq_mul_inv, ← sum_mul, he, mul_assoc]
  field_simp

theorem mean_restrict (hU : ∀ i ∈ U, i.Prime) (hT : T ⊆ U) (G : (ℕ → ℕ) → ℝ)
    (hloc : ∀ x y, (∀ i ∈ T, x i = y i) → G x = G y) :
    mean U G = mean T G := by
  rw [mean_refresh hU hT G]
  have he (x : ℕ → ℕ) : (fun y => G (refresh T x y)) = G :=
    funext fun y => hloc _ _ fun i hi => by simp [refresh, hi]
  simp_rw [he]
  rw [mean, sum_const, nsmul_eq_mul, draws_card, mul_div_cancel_left₀ _ (modulus_pos hU).ne']

def positions (B : Finset ℕ) (N : ℕ) (x : ℕ → ℕ) :=
  (range N).filter fun j => ∀ i ∈ B, x i ≠ j % i

def test (B : Finset ℕ) (F : Finset (Finset ℕ)) (S : Finset ℕ)
    (N : ℕ) (w ε v : ℝ) (x : ℕ → ℕ) (I : Finset ℕ) : Prop :=
  signal F (NullModel.row (positions B N x) x) (NullModel.row (range N) x)
    S w ε (N * v) (reciprocalSum F) I

theorem row_local (A : Finset ℕ) (x y : ℕ → ℕ) (h : ∀ i ∈ T, x i = y i) :
    NullModel.row A x T = NullModel.row A y T := by
  unfold NullModel.row hits
  congr 2
  ext j
  simp only [mem_filter]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

theorem estimator_local (F : Finset (Finset ℕ)) (S I A : Finset ℕ)
    (x y : ℕ → ℕ) (ρ : ℕ → ℝ) (h : ∀ i ∈ S ∪ I, x i = y i) :
    estimator F (NullModel.row A x) ρ S I = estimator F (NullModel.row A y) ρ S I := by
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : T \ S ⊆ I
  · have hh := row_local (T := T) A x y fun i hi => h i (by
      by_cases hs : i ∈ S
      · exact mem_union_left _ hs
      · exact mem_union_right _ (ht (mem_sdiff.mpr ⟨hi,hs⟩)))
    simp only [pinned, hh]
  · simp [sampleWeight, ht]

theorem test_local (B : Finset ℕ) (F : Finset (Finset ℕ)) (S I : Finset ℕ)
    (N : ℕ) (w ε v : ℝ) (x y : ℕ → ℕ) (h : ∀ i ∈ B ∪ (S ∪ I), x i = y i) :
    test B F S N w ε v x I ↔ test B F S N w ε v y I := by
  have hB : positions B N x = positions B N y := by
    ext j
    simp only [positions, mem_filter]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by
      rw [h i (mem_union_left _ hi)]
  have hS := fun i hi => h i (mem_union_right _ hi)
  unfold test signal
  rw [hB, estimator_local F S I (range N) x y _ hS,
    estimator_local F ∅ I (positions B N y) x y _
      (fun i hi => hS i (union_subset_union (empty_subset S) (Subset.refl I) hi))]

end PrimeCover.LargeModulus
