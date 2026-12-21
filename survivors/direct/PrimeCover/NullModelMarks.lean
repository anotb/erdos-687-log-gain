/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelRare

@[expose] public section

/-! # Probability of any mark in the comparison distribution

A mark is quantified over all possible pins, and the pin need not be
the same for different residue assignments. A union bound is affordable
because the number of pins is at most a fixed power of w.
-/

open Finset Filter
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel
open scoped Classical
open SieveTree

variable {E S A : Finset ℕ} {z ε v : ℝ} {N K : ℕ} {F : Finset (Finset ℕ)}

def pins (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.biUnion Finset.powerset

theorem mem_pins : S ∈ pins F ↔ ∃ T ∈ F, S ⊆ T := by
  simp [pins]

theorem pin_subset (hF : ∀ T ∈ F, T ⊆ E) (hs : S ∈ pins F) : S ⊆ E := by
  obtain ⟨T, ht, h⟩ := mem_pins.mp hs
  exact h.trans (hF T ht)

/-- It suffices to bound the product at each pin and sum the reciprocal
products once, regardless of how many members of F contain it. -/
theorem pins_card (hw : 1 < w z)
    (hE : ∀ p ∈ E, p.Prime ∧ w z < (p : ℝ) ∧ (p : ℝ) ≤ w z ^ (K + 1))
    (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ K+1) :
    ((pins F).card : ℝ) ≤ w z ^ ((K+1)*(K+1)) * ∏ p ∈ E, (1 + 1/(p : ℝ)) := by
  have hpos : 0 < w z := zero_lt_one.trans hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (reciprocalSum_le (fun S hs => pin_subset hF (F := F) (S := S) hs)) (by positivity))
  unfold reciprocalSum
  rw [mul_sum, ← mul_one ((pins F).card : ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun U hU => ?_
  have hsub := pin_subset hF hU
  obtain ⟨T, ht, hu⟩ := mem_pins.mp hU
  have hp : 0 < ∏ i ∈ U, (i : ℝ) :=
    prod_pos fun i hi => Nat.cast_pos.mpr (hE i (hsub hi)).1.pos
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hp, one_mul, pow_mul]
  refine le_trans ?_ (pow_le_pow_right₀ (one_le_pow₀ hw.le)
    ((card_le_card hu).trans (hm T ht)))
  rw [← prod_const]
  exact prod_le_prod₀ (fun i _ => Nat.cast_nonneg i) (fun i hi => (hE i (hsub hi)).2.2)

theorem row_eq_rowCount {b : Assignment E} (hb : b ∈ draws E)
    (A : Finset ℕ) (hT : S ⊆ E) :
    row A (extend E b) S = rowCount A (extend E b) S := by
  unfold row rowCount hits
  have ht : (A.filter fun j => ∀ i ∈ S, extend E b i = j % i) =
      A.filter fun j => ∀ i ∈ S, j ≡ extend E b i [MOD i] := by
    ext j
    simp only [mem_filter]
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
    have hp := hT hi
    have hs : extend E b i < i := by
      rw [extend, dite_eq_left hp]
      exact mem_range.mp (Fintype.mem_piFinset.mp hb ⟨i,hp⟩)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hs, eq_comm]
  rw [ht]

theorem alarm_nonneg (hw : 1 ≤ w z) (hE : ∀ i ∈ E, w z < (i : ℝ))
    (F : Finset (Finset ℕ)) (S A : Finset ℕ) (N : ℕ) (ε v : ℝ) (a : ℕ → ℕ) :
    0 ≤ alarm E F S A N (w z) ε v a := by
  unfold alarm eventMass
  refine sum_nonneg fun I hI => ?_
  split
  · exact mass_nonneg (mem_powerset.mp hI) (fun i hi =>
      ⟨(sampleRate_pos hw (hE i hi)).le, sampleRate_le_one hw (hE i hi)⟩)
  · exact le_rfl

/-- A pointwise comparison to the sum of alarm probabilities.
The existential choice of a pin can be made after the assignment b. -/
theorem mark_indicator (hw : 1 ≤ w z) (hE : ∀ i ∈ E, w z < (i : ℝ))
    (hF : ∀ T ∈ F, T ⊆ E) {b : Assignment E} (hb : b ∈ draws E)
    (A : Finset ℕ) (N : ℕ) (ε v : ℝ) :
    (if IsMarked E F z ε (N * v) (rowCount A (extend E b))
      (rowCount (range N) (extend E b)) then (1 : ℝ) else 0) ≤
      2 * ∑ S ∈ pins F, alarm E F S A N (w z) ε v (extend E b) := by
  have hnon := fun S (_ : S ∈ pins F) => alarm_nonneg hw hE F S A N ε v (extend E b)
  split
  next h =>
    obtain ⟨S, hS, hmark⟩ := h
    have he (I : Finset ℕ) (U : Finset ℕ) (P : Finset ℕ) :
        estimator F (row P (extend E b)) (sampleRate (w z)) U I =
        estimator F (rowCount P (extend E b)) (sampleRate (w z)) U I := by
      refine sum_congr rfl fun T hT => ?_
      rw [pinned, pinned, row_eq_rowCount hb _ (hF T hT)]
    have hbound : 1 / 2 ≤ alarm E F S A N (w z) ε v (extend E b) := by
      unfold alarm
      have heq : signal F (row A (extend E b)) (row (range N) (extend E b))
            S (w z) ε (N * v) (reciprocalSum F) =
          signal F (rowCount A (extend E b)) (rowCount (range N) (extend E b))
            S (w z) ε (N * v) (reciprocalSum F) := by
        funext I
        simp only [signal, he]
      rw [heq]
      exact hmark
    have h := hbound.trans (single_le_sum hnon (mem_pins.mpr hS))
    linarith only [h]
  next => exact mul_nonneg zero_le_two (sum_nonneg hnon)

/-- The fraction of assignments with a mark is smaller than any fixed
inverse power. The interval, the depth family and A can vary with z.
Only the size of A enters the small-prime hypothesis. -/
theorem eventual_rare (K M : ℕ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ {E A : Finset ℕ} {N : ℕ} {F : Finset (Finset ℕ)},
    0 < N →
    (∀ i ∈ E, i.Prime ∧ w z < (i : ℝ) ∧ (i : ℝ) ≤ w z ^ (K + 1)) →
    A ⊆ range N → (∀ T ∈ F, T ⊆ E) → (∀ T ∈ F, T.card ≤ K+1) →
    (∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * w z ^ ((U.card : ℝ) / 4)) →
    |((A.card : ℝ) - N * V₀ z) * reciprocalSum F| ≤ ε / 4 * (N * V₀ z) →
    (((draws E).filter fun b =>
      IsMarked E F z ε (N * V₀ z) (rowCount A (extend E b))
        (rowCount (range N) (extend E b))).card : ℝ) / modulusProd E ≤
      1 / w z ^ M := by
  obtain ⟨C, _, hC⟩ := product_bound K
  let d := (K + 1) * (K + 1)
  filter_upwards [eventually_LargeAt K, eventual_alarm K (d + M + 1) hε, hC,
    tendsto_w_atTop.eventually (eventually_ge_atTop (2 * C))] with z hz hal hh hc
  intro E A N F hN hE hA hF hm henv hs
  have hw := hz.one_lt_w
  have hw₀ := zero_lt_one.trans hw
  have hpos : 0 < modulusProd E := prod_pos fun i hi => Nat.cast_pos.mpr (hE i hi).1.pos
  have hcount : 2 * ((pins F).card : ℝ) ≤ w z ^ d * w z := by
    calc
      _ ≤ 2 * (w z ^ d * ∏ p ∈ E, (1 + 1/(p : ℝ))) :=
        mul_le_mul_of_nonneg_left (pins_card hw hE hF hm) zero_le_two
      _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (hh E hE) zero_le_two).trans hc)
          (pow_nonneg hw₀.le _)
  rw [natCast_card_filter]
  calc
    _ ≤ (∑ b ∈ draws E,
        2 * ∑ S ∈ pins F, alarm E F S A N (w z) ε (V₀ z) (extend E b)) / modulusProd E :=
      div_le_div_of_nonneg_right (sum_le_sum fun b hb => mark_indicator hw.le
        (fun _ hi => (hE _ hi).2.1) hF hb A N ε _) hpos.le
    _ = 2 * ∑ S ∈ pins F,
        (∑ b ∈ draws E, alarm E F S A N (w z) ε (V₀ z) (extend E b)) / modulusProd E := by
      rw [← mul_sum, sum_comm, mul_div_assoc, div_eq_mul_inv, sum_mul]
      simp only [div_eq_mul_inv]
    _ ≤ 2 * ∑ _ ∈ pins F, 1 / w z ^ (d + M + 1) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ hU =>
        hal hN hE (pin_subset hF hU) hA hF hm henv (fun _ => hs)) zero_le_two
    _ = 2 * ((pins F).card : ℝ) * (1 / w z ^ (d + M + 1)) := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ w z ^ d * w z * (1 / w z ^ (d + M + 1)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 1 / w z ^ M := by
      rw [pow_succ, pow_add]
      field_simp

end NullModel

end PrimeCover.Sampling
