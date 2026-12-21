/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Frozen
public import PrimeCover.Reciprocal

@[expose] public section

/-! # The frozen-family sandwich at individual depths and at a cut

The endpoint tests use the same assignment of progression coordinates and
an initial interval that may depend on the endpoint. Only monotonicity of
the coordinate sets and the two numerical endpoint tests enter the bound.
-/

noncomputable section
namespace PrimeCover.SieveTree.Frozen
open Finset

variable {W z ξ ε τ μ μLo μHi : ℝ} {u v t : Node} {K m : ℕ}

/-- The total count at depth m, with arbitrary coordinate set A. -/
def hits (e : ℕ → ℕ) (A : Finset ℕ) (F : Finset (Finset ℕ)) : ℝ :=
  ∑ T ∈ F, ((A.filter fun j => ∀ p ∈ T, j ≡ e p [MOD p]).card : ℝ)

theorem hits_mono (e : ℕ → ℕ) {A B : Finset ℕ} {F G : Finset (Finset ℕ)}
    (ha : A ⊆ B) (hf : F ⊆ G) : hits e A F ≤ hits e B G := by
  unfold hits
  exact le_trans (sum_le_sum fun _ _ => Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ ha)))
    (sum_le_sum_of_subset_of_nonneg hf fun _ _ _ => Nat.cast_nonneg _)

/-- One error formula works for both directions. All constants are explicit. -/
def error (ε τ ξ W z : ℝ) (m : ℕ) : ℝ :=
  ε * (1 + τ) + (τ + m * (ξ + 1 / w z)) * W ^ m

theorem error_mono (ε : ℝ) (hτ : 0 ≤ τ) (hξ : 0 ≤ ξ) (hW : 1 ≤ W)
    (hw : 0 < w z) {n : ℕ} (hm : m ≤ n) :
    error ε τ ξ W z m ≤ error ε τ ξ W z n := by
  have hW₀ := zero_le_one.trans hW
  exact add_le_add_right (mul_le_mul
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)) _)
    (pow_le_pow_right₀ hW hm) (by positivity) (by positivity)) _

theorem sandwich_scalar {X XLo XHi L LLo LHi A G : ℝ}
    (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hA : 0 ≤ A)
    (hμ₀ : 0 ≤ μLo) (h₁ : μLo ≤ μ) (h₂ : μ ≤ μHi) (h₃ : μHi ≤ (1 + τ) * μLo)
    (hx₁ : XLo ≤ X) (hx₂ : X ≤ XHi)
    (hLLo : LLo ≤ A) (hLHi : LHi ≤ A)
    (hdLo : L - LLo ≤ G) (hdHi : LHi - L ≤ G)
    (heLo : |XLo - μLo * LLo| ≤ ε * μLo) (heHi : |XHi - μHi * LHi| ≤ ε * μHi) :
    |X - μ * L| ≤ (ε * (1 + τ) + τ * A + G) * μ := by
  have hμ := hμ₀.trans h₁
  have hμ' := h₃.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have hδHi : μHi - μ ≤ τ * μ := by linarith
  have hδLo : μ - μLo ≤ τ * μ := by linarith [mul_le_mul_of_nonneg_left h₁ hτ]
  have hsum := mul_le_mul_of_nonneg_left hμ' hε
  apply abs_le.mpr
  constructor
  · have ht := mul_le_mul_of_nonneg_left (h₁.trans h₂) hε
    have hm := (mul_le_mul_of_nonneg_left hLLo (sub_nonneg.mpr h₁)).trans
      (mul_le_mul_of_nonneg_right hδLo hA)
    linarith only [hm, mul_le_mul_of_nonneg_left hdLo hμ, ht, hsum, hx₁, (abs_le.mp heLo).1]
  · have hm := (mul_le_mul_of_nonneg_left hLHi (sub_nonneg.mpr h₂)).trans
      (mul_le_mul_of_nonneg_right hδHi hA)
    linarith only [hm, mul_le_mul_of_nonneg_left hdHi hμ, hsum, hx₂, (abs_le.mp heHi).2]


/-- The frozen model at one depth, using e for the progression-coordinate
assignment, not necessarily the same as f in the original interval. -/
def Pass (f e : ℕ → ℕ) (z ε : ℝ) (v : Node) (A : Finset ℕ) (μ : ℝ) (m : ℕ) : Prop :=
  |hits e A (family f z m v) - μ * harmonic f (admission z) m v| ≤ ε * μ

/-- Bound the discrepancy on the actual progression by endpoint tests.
The length error is τ. A common upper bound W suffices for the full
reciprocal sum at the entry. -/
theorem sandwich (f e : ℕ → ℕ) (hz : LargeAt K z) (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hξ : 0 ≤ ξ) (hW₀ : 1 ≤ W) (hW : primeSum v.available ≤ W)
    (hlo : Move z ξ u v) (hhi : Move z ξ v t)
    (hμ₀ : 0 ≤ μLo) (h₁ : μLo ≤ μ) (h₂ : μ ≤ μHi) (h₃ : μHi ≤ (1 + τ) * μLo)
    {A Alo Ahi : Finset ℕ} (ha : Alo ⊆ A) (hb : A ⊆ Ahi)
    (hc : hits e A (family f z m v) = depthTotal f (admission z) raw m v)
    (hpass₁ : Pass f e z ε u Alo μLo m) (hpass₂ : Pass f e z ε t Ahi μHi m) :
    |depthTotal f (admission z) raw m v - μ * harmonic f (admission z) m v| ≤
      error ε τ ξ W z m * μ := by
  have hWU : primeSum u.available ≤ W := hlo.common.symm ▸ hW
  have hWT : primeSum t.available ≤ W := hhi.common ▸ hW
  have hn := zero_le_one.trans hW₀
  have h := sandwich_scalar hε hτ (pow_nonneg hn m) hμ₀ h₁ h₂ h₃
    (hits_mono e ha (hlo.family_mono hz f f m))
    (hits_mono e hb (hhi.family_mono hz f f m))
    (harmonic_le f z m hn hWU) (harmonic_le f z m hn hWT)
    (hlo.harmonic_gap hz hξ hW₀ hW f f m) (hhi.harmonic_gap hz hξ hW₀ hWT f f m)
    hpass₁ hpass₂
  rw [hc, add_assoc, ← add_mul] at h
  exact h

/-- Sum the discrepancy only after grouping by depth, even if some
individual progression moduli exceed the interval length. -/
theorem depthLoss_le (f e : ℕ → ℕ) (hz : LargeAt K z) (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hξ : 0 ≤ ξ) (hW₀ : 1 ≤ W) (hW : primeSum v.available ≤ W)
    (hlo : Move z ξ u v) (hhi : Move z ξ v t)
    (M : ℝ) (hμ₀ : 0 ≤ μLo) (h₁ : μLo ≤ mass M v) (h₂ : mass M v ≤ μHi)
    (h₃ : μHi ≤ (1 + τ) * μLo)
    {A Alo Ahi : Finset ℕ} (ha : Alo ⊆ A) (hb : A ⊆ Ahi)
    (hc : ∀ m ≤ K + 1, hits e A (family f z m v) = depthTotal f (admission z) raw m v)
    (hpass₁ : ∀ m ≤ K + 1, Pass f e z ε u Alo μLo m)
    (hpass₂ : ∀ m ≤ K + 1, Pass f e z ε t Ahi μHi m) :
    depthLoss f (admission z) (mass M) (K + 1) v ≤
      ((K : ℝ) + 2) * error ε τ ξ W z (K + 1) * mass M v := by
  calc
    _ ≤ ∑ _m ∈ range (K + 1 + 1), error ε τ ξ W z (K + 1) * mass M v := by
      apply sum_le_sum
      intro m hm
      have hm' := Nat.lt_succ_iff.mp (mem_range.mp hm)
      rw [depthTotal_mass]
      refine (sandwich f e hz hε hτ hξ hW₀ hW hlo hhi hμ₀ h₁ h₂ h₃ ha hb
        (hc m hm') (hpass₁ m hm') (hpass₂ m hm')).trans ?_
      exact mul_le_mul_of_nonneg_right (error_mono ε hτ hξ hW₀
        (zero_lt_one.trans hz.one_lt_w) hm') (hμ₀.trans h₁)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_add,
      Nat.cast_one]; ring

end PrimeCover.SieveTree.Frozen
