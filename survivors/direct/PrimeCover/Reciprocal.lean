/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Envelope
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-! # Uniform control of the harmonic mass within an entry

Legendre's formula suffices for a constant that may depend on the depth.
In particular the estimates apply before selecting families of descendants. -/
noncomputable section
open Finset Filter
namespace PrimeCover.SieveTree

private theorem factorial_log (n : ℕ) :
    (∑ p ∈ n.factorial.primeFactors,
        ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p) = Real.log n.factorial := by
  have h : (∏ p ∈ n.factorial.primeFactors, p ^ n.factorial.factorization p) =
      n.factorial := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
  have hr : (∏ p ∈ n.factorial.primeFactors, (p : ℝ) ^ n.factorial.factorization p) =
      n.factorial := by exact_mod_cast h
  apply Eq.trans _ (congrArg Real.log hr)
  rw [Real.log_prod (by
    intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  simp only [Real.log_pow]

private theorem twice_factor (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
    (n : ℝ) ≤ 2 * (n.factorial.factorization p : ℝ) * p := by
  have hdiv : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (Nat.lt_succ_of_lt (Nat.lt_add_one (Nat.log p n)))]
    exact le_trans (by simp : n / p ≤ n / p ^ 1)
      (single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p n + 1 + 1) by simp))
  have hle : p ≤ p * (n / p) := by
    simpa only [mul_one] using Nat.mul_le_mul_left p (show 1 ≤ n/p from Nat.div_pos hpn hp.pos)
  have hh : n ≤ 2 * n.factorial.factorization p * p := by
    have hq := Nat.mul_le_mul_left p hdiv
    have he := Nat.mod_add_div n p
    have hk := Nat.mod_lt n hp.pos
    rw [mul_assoc, mul_comm (n.factorial.factorization p) p]
    omega
  exact_mod_cast hh

theorem band_reciprocal {X : ℝ} (hx : 1 < X) (K : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ X < (p : ℝ) ∧ (p : ℝ) ≤ X ^ (K+1)) :
    (∑ p ∈ P, 1/(p : ℝ)) ≤ 2 * ((K : ℝ) + 1) := by
  let n := ⌊X ^ (K+1)⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr (one_le_pow₀ hx.le)
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hX : 0 < Real.log X := Real.log_pos hx
  have hs : P ⊆ n.factorial.primeFactors := by
    intro p h
    exact Nat.mem_primeFactors.mpr ⟨(hp p h).1, (hp p h).1.dvd_factorial.mpr
      (Nat.le_floor (hp p h).2.2), Nat.factorial_ne_zero _⟩
  apply le_of_mul_le_mul_left _ (mul_pos hnr hX)
  calc
    _ ≤ ∑ p ∈ P, 2 * ((n.factorial.factorization p : ℝ) * Real.log p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p h
      have ht := twice_factor n p (hp p h).1 (Nat.le_floor (hp p h).2.2)
      have hl := Real.log_le_log (zero_lt_one.trans hx) (hp p h).2.1.le
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (Nat.cast_pos.mpr (hp p h).1.pos)]
      exact (mul_le_mul_of_nonneg_right ht hX.le).trans
        ((mul_le_mul_of_nonneg_left hl (by positivity :
          0 ≤ 2 * (n.factorial.factorization p : ℝ) * p)).trans_eq (by ring))
    _ ≤ 2 * Real.log n.factorial := by
      rw [← factorial_log, Finset.mul_sum]
      exact sum_le_sum_of_subset_of_nonneg hs (by
        intro p h _
        have h0 : 0 ≤ Real.log p :=
          Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt.le)
        positivity)
    _ ≤ 2 * Real.log ((n : ℝ)^n) := by
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (by exact_mod_cast Nat.factorial_le_pow n)
    _ ≤ _ := by
      have hlog := Real.log_le_log hnr (Nat.floor_le (by positivity : 0 ≤ X^(K+1)))
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
      rw [Real.log_pow]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hnr.le)
        zero_le_two).trans_eq (by ring)

theorem reciprocal_bound (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ w z < (p : ℝ) ∧ (p : ℝ) ≤ w z ^ (K + 1)) →
      (∑ p ∈ P, 1/(p : ℝ)) ≤ C := by
  refine ⟨2 * ((K : ℝ)+1), by positivity, ?_⟩
  filter_upwards [eventually_LargeAt K] with z hz
  exact band_reciprocal hz.one_lt_w K

theorem product_le_exp_sum (P : Finset ℕ) :
    (∏ p ∈ P, (1 + 1/(p : ℝ))) ≤ Real.exp (∑ p ∈ P, 1/(p : ℝ)) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p _ => ?_)
  simpa only [add_comm] using Real.add_one_le_exp (1/(p : ℝ))

theorem product_bound (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ w z < (p : ℝ) ∧ (p : ℝ) ≤ w z ^ (K + 1)) →
      (∏ p ∈ P, (1 + 1/(p : ℝ))) ≤ C := by
  obtain ⟨C, _, hC⟩ := reciprocal_bound K
  refine ⟨Real.exp C, Real.exp_pos _, ?_⟩
  filter_upwards [hC] with z hz
  intro P hp
  exact (product_le_exp_sum P).trans (Real.exp_le_exp.mpr (hz P hp))

end PrimeCover.SieveTree
