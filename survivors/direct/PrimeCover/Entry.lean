/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Interior
public import PrimeCover.Reciprocal

@[expose] public section

/-! # The cost of a terminal entry at the shorter counting length

There is no restriction on descendant hit counts in the exceptional case. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace PrimeCover.SieveTree
variable {f : ℕ → ℕ} {z a : ℝ} {K N : ℕ} {v : Node}

theorem abs_poly_le (w : ℝ) (P : Finset ℕ) (i : Bool) (r : ℝ) :
    |History.referencePolynomial w P i r| ≤ ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by
  unfold History.referencePolynomial
  have hn (ps : List ℕ) : 0 ≤ History.prefixWeight ps := by
    rw [Interior.weight_eq]
    positivity
  calc
    _ ≤ ∑ ps ∈ History.referencePrefixes w P i r,
          |(-1 : ℝ) ^ ps.length * History.prefixWeight ps| := abs_sum_le_sum_abs _ _
    _ = ∑ ps ∈ History.referencePrefixes w P i r, History.prefixWeight ps := by
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hn _)]
    _ ≤ ∑ ps ∈ History.decreasingPrefixes P, History.prefixWeight ps :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun ps _ _ => hn ps)
    _ = _ := by
      have hi : Set.InjOn (fun T : Finset ℕ => T.sort (· ≥ ·)) (P.powerset : Set (Finset ℕ)) := by
        intro T _ U _ h
        simpa using congrArg List.toFinset h
      rw [History.decreasingPrefixes, sum_image hi, prod_one_add]
      apply sum_congr rfl
      intro T _
      rw [History.prefixWeight, ← List.prod_toFinset (fun p : ℕ => (p : ℝ)⁻¹) (T.sort_nodup (· ≥ ·))]
      simp

/-- A first passage is identified by its actual parent. -/
def Entry (f : ℕ → ℕ) (z : ℝ) (N K : ℕ) (v : Node) : Prop :=
  ∃ u p, Included f z N u ∧ p ∈ children (admission z) u ∧
    (K : ℝ) < residual z u ∧ residual z v ≤ K ∧ v = child f u p

theorem Entry.included (he : Entry f z N K v) : Included f z N v := by
  obtain ⟨u, p, hu, hp, _, _, rfl⟩ := he
  exact hu.step hp

theorem Entry.range (he : Entry f z N K v) (hz : LargeAt K z) :
    (K : ℝ)/3 < residual z v ∧ residual z v ≤ K := by
  obtain ⟨u, p, hu, hp, hlo, hhi, rfl⟩ := he
  exact ⟨(entry_bounds hu hz hp hlo hhi).2.1, hhi⟩

theorem Entry.band (he : Entry f z N K v) (hz : LargeAt K z) :
    ∀ q ∈ v.available, q.Prime ∧ w z < (q : ℝ) ∧ (q : ℝ) ≤ w z ^ (K + 1) := by
  intro q hq
  have hs := he.included.safe hz
  refine ⟨he.included.available_prime hq, hs.large q hq, ?_⟩
  obtain ⟨u, p, hu, hp, hlo, hhi, rfl⟩ := he
  have hqp : q < p := (Finset.mem_filter.mp hq).2
  have hlog := (div_le_iff₀ (Real.log_pos hz.one_lt_w)).mp
    ((entry_bounds hu hz hp hlo hhi).2.2.trans hhi)
  have hw := zero_lt_one.trans hz.one_lt_w
  apply le_trans (Nat.cast_le.mpr hqp.le)
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hqp)) (pow_pos hw _)).mp
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  linarith [Real.log_pos hz.one_lt_w]

theorem mass_nonneg (a z : ℝ) (v : Node) : 0 ≤ sieveMass a z v :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (V₀_pos z).le) (Nat.cast_nonneg _)

theorem Entry.abs_reference (he : Entry f z N K v) (hz : LargeAt K z) (a : ℝ) :
    |reference f (admission z) (sieveMass a z) v| ≤
      sieveMass a z v * Real.exp (2 * ((K : ℝ) + 1)) := by
  have hs := he.included.safe hz
  have hp : ∀ p ∈ v.available, 0 < p := fun _ h => hs.prime_pos hz.one_lt_w h
  rw [sieveMass, reference_mass, History.polynomial_eq f hz.ref_pos hs.prod_pos hp, abs_mul,
    ← sieveMass, abs_of_nonneg (mass_nonneg a z v)]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg a z v)
  exact (abs_poly_le _ _ _ _).trans ((product_le_exp_sum _).trans
    (Real.exp_le_exp.mpr (band_reciprocal hz.one_lt_w K _ (he.band hz))))

theorem exceptional_cost (hs : Interior.InputSieve) (a : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in atTop,
      ∀ (f : ℕ → ℕ) (u : Node), Entry f z (lengthAt a z) K u →
      count f u + |reference f (admission z) (sieveMass a z) u| ≤ C * sieveMass a z u := by
  obtain ⟨D, hd, h⟩ := Interior.raw_upper hs a
  filter_upwards [h] with K hK
  refine ⟨D + Real.exp (2 * ((K : ℝ) + 1)), by positivity, ?_⟩
  filter_upwards [hK, eventually_LargeAt K] with z hZ hz
  intro f u hu
  have hc : count f u ≤ raw u :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  rw [add_mul, mul_comm (Real.exp _)]
  exact add_le_add (hc.trans (hZ f u hu.included (hu.range hz).1)) (hu.abs_reference hz a)

end PrimeCover.SieveTree
