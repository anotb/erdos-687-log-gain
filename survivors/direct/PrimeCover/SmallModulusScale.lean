/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusSieve

@[expose] public section

/-! # A single height cutoff for all sparse progression comparisons

The cutoff is chosen before the bin width and the interval itself.
The powers of w account separately for the level remainder, the local
density lower bound, and the prescribed progression.
-/

open Finset Filter
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open SieveTree LargeModulus

def RelativeRemainder : Prop :=
  ∀ q : ℝ, 0 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ ξ : ℝ, 0 < ξ → ∀ η : ℝ, 0 < η →
    ∀ᶠ z : ℝ in atTop, ∀ (H : ℕ) (Y : ℝ), 0 < H → (H:ℝ) ≤ Y → ξ * w z ^ C ≤ Y →
      4 * (H.divisors.card:ℝ) * (H:ℝ) / (Y * H.totient) * w z ^ q ≤ η

def tested (K M : ℕ) := 2 * (K+1) + 16 * (M+1) * (K+1)

def SiftRegime (K M : ℕ) (C ξ ζ z : ℝ) : Prop :=
  ∀ (H : ℕ) (b c : ℝ) (B P : Finset ℕ) (d n : ℕ),
    0 < H → b < c → (H:ℝ) ≤ c-b → ξ * w z ^ C ≤ c-b →
    B ⊆ LargeModulus.small z → (∀ p ∈ B, H.Coprime p) →
    (∀ p ∈ P, p.Prime ∧ w z < (p:ℝ) ∧ (p:ℝ) ≤ w z ^ (K+1)) →
    (∀ p ∈ P, H.Coprime p) → (∀ _ ∈ B, d ≤ 2) → n ≤ tested K M →
    ProgressionBounds (intervalUnits H b c) (weight H (c-b)) B P d n (1-ζ) (1+ζ)

theorem sift_regime (hs : SieveEstimate) (hr : RelativeRemainder)
    (K M : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, 0 < ξ → ∀ᶠ z : ℝ in atTop, SiftRegime K M C ξ ζ z := by
  let s := max (480024:ℝ) (-96 * Real.log (ζ/2))
  have hs₀ : 480024 ≤ s := le_max_left _ _
  have he : Real.exp (-s/96) ≤ ζ/2 := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp]
    linarith [le_max_right (480024:ℝ) (-96 * Real.log (ζ/2))]
  let r := (K+1) * tested K M
  let q := s*2 + 3 + (r:ℝ)
  have hq : 0 ≤ q := by unfold q; linarith [Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨C,hC,h⟩ := hr q hq
  refine ⟨C,hC,fun ξ hξ => ?_⟩
  filter_upwards [h ξ hξ (ζ/2) (by positivity), tendsto_w_atTop.eventually (eventually_ge_atTop 2)]
    with z hz hw
  intro H b c B P d n hh hbc hy hcy hb hcop hp hcop' hd hn
  have hw₁ : 1 ≤ w z := by linarith
  have hw₀ := zero_lt_one.trans_le hw₁
  have hdis : Disjoint B P := Disjoint.mono_left hb (small_disjoint hw₁
    (fun p h => (hp p h).2.1))
  refine hs.bounds (U := w z ^ r) hw hs₀ hh hb hcop hbc (fun p h => (hp p h).1)
    hcop' hdis hd hζ.le he ?_ ?_
  · intro Q hQ hnQ
    have hpow : modulusProd Q ≤ ∏ _ ∈ Q, w z ^ (K+1) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p h => (hp p (hQ h)).2.2
    rw [prod_const, ← pow_mul] at hpow
    exact hpow.trans (pow_le_pow_right₀ hw₁ (Nat.mul_le_mul_left _ (hnQ.trans hn)))
  · have hpow : w z ^ q = (w z ^ s)^2 * w z^3 * w z^r := by
      unfold q
      rw [Real.rpow_add hw₀, Real.rpow_add hw₀, Real.rpow_natCast]
      rw [show w z ^ (s*2) = (w z ^ s)^2 by
        simpa using Real.rpow_mul_natCast hw₀.le s 2]
      norm_num
    have ha := hz H (c-b) hh hy hcy
    rw [hpow] at ha
    simpa only [mul_assoc] using ha

end SmallModulus

end PrimeCover.Sampling
