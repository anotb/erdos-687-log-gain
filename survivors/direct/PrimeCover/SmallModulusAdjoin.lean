/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusCylinder

@[expose] public section

/-! # Integrating out the primes which divide the small modulus

When the local hit classes on a group of primes are conditionally
uniform, erase those primes from every sparse comparison. The exact
probability factor they supply is the same on the two sides. No lower
bound for this factor is needed, even at a fully excluded prime.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open NullModel LargeModulus

variable {B E Q D U V P : Finset ℕ} {ν μ : Law} {N d n : ℕ} {L R : ℝ}

def replace (U V : Finset ℕ) (x y : Classes) : Classes :=
  (refresh U x.1 y.1, refresh V x.2 y.2)

def Law.adjoin (ν : Law) (U V : Finset ℕ) : Law where
  eval f := ν.eval fun x => (Law.uniform U V).eval fun y => f (replace U V x y)
  add f g := by simp_rw [Law.add]
  mul c f := by simp_rw [Law.mul]
  mono h := ν.mono fun _ => (Law.uniform U V).mono fun _ => h _

theorem cylinder_replace (B D Q U V : Finset ℕ) (r : ℕ → ℕ) (x y : Classes) :
    cylinder B D Q r (replace U V x y) ↔
      cylinder (B \ U) D (Q \ V) r x ∧ cylinder (B ∩ U) D (Q ∩ V) r y := by
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨⟨fun j hj p hp => ?_,fun p hp => ?_⟩,⟨fun j hj p hp => ?_,fun p hp => ?_⟩⟩
    · obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
      simpa only [replace, refresh, ite_eq_right h₂] using ha j hj p h₁
    · obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
      simpa only [replace, refresh, ite_eq_right h₂] using hb p h₁
    · obtain ⟨h₁,h₂⟩ := mem_inter.mp hp
      simpa only [replace, refresh, ite_eq_left h₂] using ha j hj p h₁
    · obtain ⟨h₁,h₂⟩ := mem_inter.mp hp
      simpa only [replace, refresh, ite_eq_left h₂] using hb p h₁
  · rintro ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
    constructor
    · intro j hj p hp
      by_cases h : p ∈ U
      · simpa only [replace, refresh, ite_eq_left h] using hc j hj p (mem_inter.mpr ⟨hp,h⟩)
      · simpa only [replace, refresh, ite_eq_right h] using ha j hj p (mem_sdiff.mpr ⟨hp,h⟩)
    · intro p hp
      by_cases h : p ∈ V
      · simpa only [replace, refresh, ite_eq_left h] using hd p (mem_inter.mpr ⟨hp,h⟩)
      · simpa only [replace, refresh, ite_eq_right h] using hb p (mem_sdiff.mpr ⟨hp,h⟩)

theorem Law.adjoin_prob (ν : Law) (B D Q U V : Finset ℕ) (r : ℕ → ℕ) :
    (ν.adjoin U V).prob (cylinder B D Q r) =
      (Law.uniform U V).prob (cylinder (B ∩ U) D (Q ∩ V) r) *
        ν.prob (cylinder (B \ U) D (Q \ V) r) := by
  let G := (Law.uniform U V).prob (cylinder (B ∩ U) D (Q ∩ V) r)
  have heq (x) : (Law.uniform U V).eval (fun y =>
      if cylinder B D Q r (replace U V x y) then 1 else 0) =
      G * (if cylinder (B \ U) D (Q \ V) r x then 1 else 0) := by
    split
    next hx =>
      rw [mul_one]
      unfold G Law.prob
      congr 1
      funext y
      simp only [cylinder_replace, hx, true_and]
    next hx =>
      rw [mul_zero]
      refine Eq.trans ?_ (Law.uniform U V).zero
      congr 1
      funext y
      exact ite_eq_right fun h => hx ((cylinder_replace _ _ _ _ _ _ _ _).mp h).1
  change ν.eval (fun x => (Law.uniform U V).eval (fun y =>
    if cylinder B D Q r (replace U V x y) then 1 else 0)) = _
  simp_rw [heq, ν.mul]
  rfl

theorem mean_swap (B E : Finset ℕ) (f : (ℕ → ℕ) → (ℕ → ℕ) → ℝ) :
    mean B (fun a => mean E (f a)) = mean E (fun b => mean B (fun a => f a b)) := by
  simp only [mean, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  ring

theorem Law.adjoin_uniform (hb : ∀ i ∈ B, i.Prime) (he : ∀ i ∈ E, i.Prime)
    (hu : U ⊆ B) (hv : V ⊆ E) (f : Classes → ℝ) :
    ((Law.uniform B E).adjoin U V).eval f = (Law.uniform B E).eval f := by
  change mean B (fun a => mean E (fun b => mean U (fun c => mean V
      (fun e => f (refresh U a c, refresh V b e))))) =
    mean B (fun a => mean E (fun b => f (a,b)))
  rw [mean_refresh hb hu (fun a => mean E (fun b => f (a,b)))]
  congr 1
  funext a
  rw [mean_swap E U (fun b c => mean V (fun e => f (refresh U a c, refresh V b e)))]
  congr 1
  funext c
  exact (mean_refresh he hv (fun b => f (refresh U a c,b))).symm

theorem Compares.adjoin (hc : Compares (B \ U) N (P \ V) d n ν μ L R) :
    Compares B N P d n (ν.adjoin U V) (μ.adjoin U V) L R := by
  intro D hd hd' Q hq hq' r
  have h := hc D hd hd' (Q \ V) (sdiff_subset_sdiff hq (Subset.refl V))
    ((card_le_card sdiff_subset).trans hq') r
  rw [Law.adjoin_prob, Law.adjoin_prob, mul_left_comm L, mul_left_comm R]
  exact mul_le_mul_of_nonneg_left h ((Law.uniform U V).prob_nonneg _)

theorem Compares.adjoin_upper (hb : ∀ i ∈ B, i.Prime) (he : ∀ i ∈ E, i.Prime)
    (hu : U ⊆ B) (hv : V ⊆ E)
    (hc : Compares (B \ U) N (P \ V) d n ν (Law.uniform B E) L R) :
    Compares B N P d n (ν.adjoin U V) (Law.uniform B E) L R := by
  intro D hd hd' Q hq hq' r
  have h := hc.adjoin D hd hd' Q hq hq' r
  unfold Law.prob at *
  rwa [Law.adjoin_uniform hb he hu hv] at h

theorem Compares.adjoin_lower (hb : ∀ i ∈ B, i.Prime) (he : ∀ i ∈ E, i.Prime)
    (hu : U ⊆ B) (hv : V ⊆ E)
    (hc : Compares (B \ U) N (P \ V) d n (Law.uniform B E) ν L R) :
    Compares B N P d n (Law.uniform B E) (ν.adjoin U V) L R := by
  intro D hd hd' Q hq hq' r
  have h := hc.adjoin D hd hd' Q hq hq' r
  unfold Law.prob at *
  rwa [Law.adjoin_uniform hb he hu hv] at h

end SmallModulus

end PrimeCover.Sampling
