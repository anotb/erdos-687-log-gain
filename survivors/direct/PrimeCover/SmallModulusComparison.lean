/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusMoment

@[expose] public section

/-! # Distortion of the centered square and the positive pinned moment

At the basic test the mass and the second raw moment require only
upper comparisons. The first raw moment requires a lower comparison.
At a nonempty pin, an upper comparison alone suffices for every power.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open NullModel LargeModulus

variable {B E S I : Finset ℕ} {N h m : ℕ} {F : Finset (Finset ℕ)}
  {X ζ u : ℝ} {ν μ : Law}

theorem Law.square (ν : Law) (f : Classes → ℝ) (u : ℝ) :
    ν.eval (fun x => (f x - u)^2) =
      ν.eval (fun x => (f x)^2) - (2*u) * ν.eval f + u^2 * ν.eval (fun _ => 1) := by
  rw [← ν.mul, ← ν.mul, ← ν.sub, ← ν.add]
  congr 1
  funext x
  ring

theorem centered_comparison {f : Classes → ℝ} (hζ : 0 ≤ ζ) (hu : 0 ≤ u)
    (hμ : μ.eval (fun _ => 1) = 1)
    (h₀ : ν.eval (fun _ => 1) ≤ (1 + ζ) * μ.eval (fun _ => 1))
    (h₁ : (1 - ζ) * μ.eval f ≤ ν.eval f)
    (h₂ : ν.eval (fun x => (f x)^2) ≤ (1 + ζ) * μ.eval (fun x => (f x)^2)) :
    ν.eval (fun x => (f x - u)^2) ≤
      (1 + 2 * ζ) * μ.eval (fun x => (f x - u)^2) + 8 * ζ * u^2 := by
  have haux := μ.nonneg (f := fun x => (f x - 3*u)^2) (fun _ => sq_nonneg _)
  rw [μ.square, hμ] at haux
  rw [ν.square, μ.square, hμ]
  rw [hμ] at h₀
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hu,
    mul_le_mul_of_nonneg_left h₀ (sq_nonneg u), mul_nonneg hζ haux]

def BasicOK (B E I : Finset ℕ) (N m : ℕ) (ζ : ℝ) (ν : Law) : Prop :=
  Compares B N I 2 (2*m) ν (Law.uniform B E) 1 (1+ζ) ∧
    Compares B N I 1 m (Law.uniform B E) ν (1-ζ) 1

def PinOK (E S I : Finset ℕ) (N m h : ℕ) (ν : Law) : Prop :=
  Compares ∅ N (S ∪ I) h (h*m) ν (Law.uniform ∅ E) 1 2

theorem BasicOK.second (hc : BasicOK B E I N m ζ ν)
    (hb : ∀ p ∈ B, p.Prime) (he : ∀ p ∈ E, p.Prime)
    (hX : 0 ≤ X) (hζ : 0 ≤ ζ) (hu : 0 ≤ u) (hm : ∀ T ∈ F, T.card ≤ m) :
    ν.eval (fun x => (basicValue B N F X I x.1 x.2 - u)^2) ≤
    (1 + 2 * ζ) * mean B (fun a => mean E
      (fun b => (basicValue B N F X I a b - u)^2)) + 8 * ζ * u^2 := by
  obtain ⟨ha,hb'⟩ := hc
  have ha' : Compares B N (∅ ∪ I) 2 (2*m) ν (Law.uniform B E) 1 (1+ζ) := by simpa using ha
  have hb'' : Compares B N (∅ ∪ I) 1 m (Law.uniform B E) ν (1-ζ) 1 := by simpa using hb'
  refine centered_comparison hζ hu (Law.uniform_total hb he) ?_ ?_ ?_
  · simpa only [one_mul] using ha.total
  · simpa only [value_basic, pow_one, one_mul] using
      hb''.moment hX hm (show 1 ≤ 1 from le_rfl) (by simp)
  · simpa only [value_basic, one_mul] using
      ha'.moment hX hm (show 2 ≤ 2 from le_rfl) le_rfl

theorem PinOK.raw (hc : PinOK E S I N m h ν) (hX : 0 ≤ X) (hm : ∀ T ∈ F, T.card ≤ m) :
    ν.eval (fun x => (pinValue S N F X I x.2)^h) ≤
      2 * mean E (fun b => (pinValue S N F X I b)^h) := by
  unfold PinOK at hc
  have ha := hc.moment hX hm (show h ≤ h from le_rfl) le_rfl
  have he : ∀ p ∈ (∅ : Finset ℕ), p.Prime := by simp
  simpa only [value_pin, Law.uniform, mean_const he, one_mul] using ha

theorem BasicOK.tail (hc : BasicOK B E I N m ζ ν)
    (hb : ∀ p ∈ B, p.Prime) (he : ∀ p ∈ E, p.Prime)
    (hX : 0 ≤ X) (hζ : 0 ≤ ζ) (hu : 0 ≤ u) (hm : ∀ T ∈ F, T.card ≤ m)
    {t : ℝ} (ht : 0 < t) :
    ν.prob (fun x => t < |basicValue B N F X I x.1 x.2 - u|) ≤
    ((1 + 2 * ζ) * mean B (fun a => mean E
      (fun b => (basicValue B N F X I a b - u)^2)) + 8 * ζ * u^2) / t^2 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (hc.second hb he hX hζ hu hm) (sq_nonneg _))
  exact ν.tail (pow_pos ht _) (fun _ => sq_nonneg _) fun x hx =>
    (pow_le_pow_left₀ ht.le hx.le 2).trans_eq (sq_abs _)

theorem PinOK.tail (hc : PinOK E S I N m h ν) (hX : 0 ≤ X) (hm : ∀ T ∈ F, T.card ≤ m)
    {t : ℝ} (ht : 0 < t) :
    ν.prob (fun x => t < pinValue S N F X I x.2) ≤
      2 * mean E (fun b => (pinValue S N F X I b)^h) / t^h := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (hc.raw hX hm) (pow_pos ht _).le)
  refine ν.tail (pow_pos ht _) (fun x => pow_nonneg ?_ _) fun x hx =>
    pow_le_pow_left₀ ht.le hx.le h
  rw [← value_pin N F S I X x]
  exact value_nonneg hX x

end SmallModulus

end PrimeCover.Sampling
