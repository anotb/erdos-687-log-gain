/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusLaw

@[expose] public section

/-! # Transfer of all raw moments from sparse prescribed events

A term involving h rows avoids at most h small-prime coordinates and
prescribes hits at at most hm primes from the sample and the pin. We
merge requirements recursively. Inconsistent hits give the zero
function and repeated congruent hits cost only one prescribed residue.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open NullModel LargeModulus

variable {B D E Q T S I P : Finset ℕ} {N j h m n d : ℕ} {F : Finset (Finset ℕ)}
  {w L R : ℝ} {ν μ : Law}

def restricted (ν : Law) (A : Classes → Prop) (f : Classes → ℝ) (h : ℕ) : ℝ :=
  ν.eval fun x => if A x then (f x)^h else 0

theorem restricted_step (ν : Law) (L : ℝ) (A : Classes → Prop)
    (B : Finset ℕ) (N : ℕ) (F : Finset (Finset ℕ)) (S I : Finset ℕ) (w : ℝ) (h : ℕ) :
    L * restricted ν A (value B N F S I w) (h+1) =
    ∑ T ∈ active F S I, ∑ j ∈ range N, sampleWeight (sampleRate w) (T \ S) I *
      (L * restricted ν (fun x => A x ∧ rowEvent B T j x) (value B N F S I w) h) := by
  let f := value B N F S I w
  have he (x : Classes) : (if A x then f x ^ (h+1) else 0) =
      ∑ T ∈ active F S I, ∑ j ∈ range N, sampleWeight (sampleRate w) (T \ S) I *
        (if A x ∧ rowEvent B T j x then f x ^ h else 0) := by
    rw [pow_succ]
    have heq : f x = _ := value_expand B N F S I w x
    conv_lhs => arg 2; rhs; rw [heq]
    by_cases hx : A x
    · simp only [hx, true_and, ite_true, mul_sum]
      refine sum_congr rfl fun T _ => sum_congr rfl fun j _ => ?_
      split <;> ring
    · simp [hx]
  unfold restricted
  change L * ν.eval (fun x => if A x then f x ^ (h+1) else 0) = _
  simp_rw [he, ν.sum, ν.mul, mul_sum]
  refine sum_congr rfl fun T _ => sum_congr rfl fun j _ => ?_
  change L * (_ * _) = _
  rw [mul_left_comm]
  congr 3
  funext x
  split_ifs <;> rfl

theorem Compares.restricted_moment (hc : Compares B N (S ∪ I) d n ν μ L R)
    (hw : 0 ≤ w) (hm : ∀ T ∈ F, T.card ≤ m)
    (hd : D ⊆ range N) (hQ : Q ⊆ S ∪ I)
    (hd' : D.card + h ≤ d) (hQ' : Q.card + h*m ≤ n) (r : ℕ → ℕ) :
    L * restricted ν (cylinder B D Q r) (value B N F S I w) h ≤
    R * restricted μ (cylinder B D Q r) (value B N F S I w) h := by
  induction h generalizing D Q r with
  | zero =>
    simpa only [restricted, zero_mul, add_zero, pow_zero, Law.prob] using
      hc D hd (by omega) Q hQ (by simpa using hQ') r
  | succ h ih =>
    rw [restricted_step, restricted_step]
    refine sum_le_sum fun T hT => sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left ?_ (coeff_nonneg hw _ _)
    have hcT := (mem_filter.mp hT)
    have hsub : T ⊆ S ∪ I := by
      intro i hi
      by_cases hi' : i ∈ S
      · exact mem_union_left _ hi'
      · exact mem_union_right _ (hcT.2.2 (mem_sdiff.mpr ⟨hi, hi'⟩))
    by_cases h : ∃ x, cylinder B D Q r x ∧ rowEvent B T j x
    · obtain ⟨x,hx⟩ := h
      have he : (fun y => cylinder B D Q r y ∧ rowEvent B T j y) =
          cylinder B (insert j D) (Q ∪ T) x.2 := funext fun y => propext (merge hx y)
      rw [he]
      refine ih (insert_subset hj hd) (union_subset hQ hsub) ?_ ?_ _
      · have := card_insert_le j D
        omega
      · rw [Nat.succ_mul] at hQ'
        have := hm T hcT.1
        have := card_union_le Q T
        omega
    · have he (x : Classes) : ¬ (cylinder B D Q r x ∧ rowEvent B T j x) :=
        fun hx => h ⟨x,hx⟩
      simp [restricted, he, ν.zero, μ.zero]

theorem Compares.moment (hc : Compares B N (S ∪ I) d n ν μ L R)
    (hw : 0 ≤ w) (hm : ∀ T ∈ F, T.card ≤ m) (hd : h ≤ d) (hn : h*m ≤ n) :
    L * ν.eval (fun x => (value B N F S I w x)^h) ≤
    R * μ.eval (fun x => (value B N F S I w x)^h) := by
  simpa [restricted, cylinder] using hc.restricted_moment hw hm
    (empty_subset _) (empty_subset _) (by simpa using hd : (∅:Finset ℕ).card + h ≤ d)
    (by simpa using hn) (fun _ => 0)

theorem Compares.total (hc : Compares B N P d n ν μ L R) :
    L * ν.eval (fun _ => 1) ≤ R * μ.eval (fun _ => 1) := by
  simpa [Law.prob, cylinder] using hc ∅ (empty_subset _) (by simp)
    ∅ (empty_subset _) (by simp) (fun _ => 0)

theorem value_basic (B : Finset ℕ) (N : ℕ) (F : Finset (Finset ℕ))
    (I : Finset ℕ) (w : ℝ) (x : Classes) :
    value B N F ∅ I w x = basicValue B N F w I x.1 x.2 := rfl

theorem value_pin (N : ℕ) (F : Finset (Finset ℕ)) (S I : Finset ℕ) (w : ℝ)
    (x : Classes) : value ∅ N F S I w x = pinValue S N F w I x.2 := by
  have he : positions ∅ N x.1 = range N := by simp [positions]
  rw [value, he, pinValue]

end SmallModulus

end PrimeCover.Sampling
