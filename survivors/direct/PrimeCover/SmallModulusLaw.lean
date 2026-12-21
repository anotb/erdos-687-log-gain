/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelPinned

@[expose] public section

/-! # Positive finite laws for the small-modulus comparison

The first assignment supplies the avoidance conditions. The second
supplies the required hits. The comparison law is a product but the
transferred law need not be normalized or have independent components.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open NullModel LargeModulus

abbrev Classes := (ℕ → ℕ) × (ℕ → ℕ)

structure Law where
  eval : (Classes → ℝ) → ℝ
  add : ∀ f g, eval (fun x => f x + g x) = eval f + eval g
  mul : ∀ c : ℝ, ∀ f, eval (fun x => c * f x) = c * eval f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → eval f ≤ eval g

namespace Law

variable (ν : Law)

theorem zero : ν.eval (fun _ => 0) = 0 := by
  simpa using ν.mul 0 (fun _ => 1)

theorem sub (f g : Classes → ℝ) :
    ν.eval (fun x => f x - g x) = ν.eval f - ν.eval g := by
  simp_rw [sub_eq_add_neg, ← neg_one_mul (g _), ν.add, ν.mul, neg_one_mul]

theorem nonneg {f : Classes → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ ν.eval f :=
  ν.zero.ge.trans (ν.mono hf)

theorem sum {ι : Type} (s : Finset ι) (f : ι → Classes → ℝ) :
    ν.eval (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, ν.eval (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ν.zero]
  | @insert i s hi ih => simp_rw [sum_insert hi, ν.add, ih]

def prob (A : Classes → Prop) : ℝ := ν.eval fun x => if A x then 1 else 0

theorem prob_nonneg (A : Classes → Prop) : 0 ≤ ν.prob A :=
  ν.nonneg fun x => by split <;> norm_num

theorem tail {u : ℝ} (hu : 0 < u) {A : Classes → Prop} {f : Classes → ℝ}
    (h : ∀ x, 0 ≤ f x) (hA : ∀ x, A x → u ≤ f x) :
    ν.prob A ≤ ν.eval f / u := by
  rw [le_div_iff₀ hu, mul_comm, prob, ← ν.mul]
  refine ν.mono fun x => ?_
  by_cases hx : A x
  · simpa [hx] using hA x hx
  · simpa [hx] using h x

/-- A weighted list of pairs of assignments. Repetitions and total
mass different from one are allowed. -/
def finite {Ω : Type} (s : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (a : Ω → Classes) : Law where
  eval f := ∑ i ∈ s, p i * f (a i)
  add f g := by simp_rw [mul_add, sum_add_distrib]
  mul c f := by simp_rw [mul_left_comm _ c, mul_sum]
  mono h := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h _) (hp _ hi)

def uniform (B E : Finset ℕ) : Law where
  eval f := mean B fun a => mean E fun b => f (a,b)
  add f g := by simp only [mean, sum_add_distrib, add_div]
  mul c f := by simp only [mean, ← mul_sum, mul_div_assoc]
  mono h := mean_mono _ fun _ _ => mean_mono _ fun _ _ => h _

theorem uniform_total {B E : Finset ℕ} (hb : ∀ p ∈ B, p.Prime)
    (he : ∀ p ∈ E, p.Prime) : (uniform B E).eval (fun _ => 1) = 1 := by
  simp only [uniform, mean_const he, mean_const hb]

end Law

variable {B D E Q T S I P : Finset ℕ} {N j h m n d : ℕ} {F : Finset (Finset ℕ)}
  {w L R : ℝ} {ν μ : Law}

/-- Avoid every coordinate in D at every small prime, and hit the
single required residue r at each selected large prime. -/
def cylinder (B D Q : Finset ℕ) (r : ℕ → ℕ) (x : Classes) : Prop :=
  (∀ j ∈ D, ∀ p ∈ B, x.1 p ≠ j % p) ∧ ∀ p ∈ Q, x.2 p = r p

def Compares (B : Finset ℕ) (N : ℕ) (P : Finset ℕ) (d n : ℕ)
    (ν μ : Law) (L R : ℝ) : Prop :=
  ∀ D ⊆ range N, D.card ≤ d → ∀ Q ⊆ P, Q.card ≤ n →
    ∀ r : ℕ → ℕ, L * ν.prob (cylinder B D Q r) ≤ R * μ.prob (cylinder B D Q r)

def rowEvent (B T : Finset ℕ) (j : ℕ) (x : Classes) : Prop :=
  (∀ p ∈ B, x.1 p ≠ j % p) ∧ ∀ p ∈ T, x.2 p = j % p

theorem merge {r : ℕ → ℕ} {x₀ : Classes}
    (h₀ : cylinder B D Q r x₀ ∧ rowEvent B T j x₀) (x : Classes) :
    (cylinder B D Q r x ∧ rowEvent B T j x) ↔
      cylinder B (insert j D) (Q ∪ T) x₀.2 x := by
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    refine ⟨by rw [forall_mem_insert]; exact ⟨h₃,h₁⟩, fun p hp => ?_⟩
    rcases mem_union.mp hp with hp | hp
    · exact (h₂ p hp).trans (h₀.1.2 p hp).symm
    · exact (h₄ p hp).trans (h₀.2.2 p hp).symm
  · rintro ⟨h₁,h₂⟩
    rw [forall_mem_insert] at h₁
    obtain ⟨h₃,h₄⟩ := h₁
    exact ⟨⟨h₄,fun p hp => (h₂ p (mem_union_left _ hp)).trans (h₀.1.2 p hp)⟩,
      ⟨h₃, fun p hp => (h₂ p (mem_union_right _ hp)).trans (h₀.2.2 p hp)⟩⟩

def active (F : Finset (Finset ℕ)) (S I : Finset ℕ) :=
  F.filter fun T => S ⊆ T ∧ T \ S ⊆ I

def value (B : Finset ℕ) (N : ℕ) (F : Finset (Finset ℕ)) (S I : Finset ℕ)
    (w : ℝ) (x : Classes) : ℝ :=
  estimator F (NullModel.row (positions B N x.1) x.2) (sampleRate w) S I

theorem value_expand (B : Finset ℕ) (N : ℕ) (F : Finset (Finset ℕ)) (S I : Finset ℕ)
    (w : ℝ) (x : Classes) :
    value B N F S I w x = ∑ T ∈ active F S I, ∑ j ∈ range N,
      sampleWeight (sampleRate w) (T \ S) I * (if rowEvent B T j x then 1 else 0) := by
  rw [value, estimator, active, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : S ⊆ T ∧ T \ S ⊆ I
  · rw [ite_eq_left h, pinned, ite_eq_left h.1, ← mul_sum, sum_boole, mul_comm]
    have heq : hits (positions B N x.1) x.2 T =
        (range N).filter (fun j => rowEvent B T j x) := by
      ext j
      rw [hits, positions, mem_filter, mem_filter, mem_filter, rowEvent, and_assoc]
    rw [NullModel.row, heq]
  · rw [ite_eq_right h]
    by_cases hs : S ⊆ T
    · simp [sampleWeight, show ¬ T \ S ⊆ I from fun ht => h ⟨hs,ht⟩]
    · simp [pinned,hs]

theorem coeff_nonneg (hw : 0 ≤ w) (U I : Finset ℕ) :
    0 ≤ sampleWeight (sampleRate w) U I := by
  unfold sampleWeight sampleRate
  split
  · exact div_nonneg zero_le_one (prod_nonneg fun _ _ => by positivity)
  · exact le_rfl

theorem value_nonneg (hw : 0 ≤ w) (x : Classes) : 0 ≤ value B N F S I w x := by
  rw [value_expand]
  refine sum_nonneg fun T _ => sum_nonneg fun j _ => mul_nonneg (coeff_nonneg hw _ _) ?_
  split <;> norm_num

end SmallModulus

end PrimeCover.Sampling
