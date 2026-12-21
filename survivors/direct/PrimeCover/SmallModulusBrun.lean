/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusSieve

@[expose] public section

/-! # Per-fibre prime bound for the arithmetic part of transfer -/

open Finset Filter
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open LargeModulus

def Fibres (d : Bin) (z b c A : ℝ) : Prop :=
  ∀ T₀ T₁ : ℕ, 0 < T₀ → 0 < T₁ → T₀ ∣ d.H → T₁.Coprime d.H →
    (T₀:ℝ) * T₁ ≤ LargeModulus.scale z ^ 2 →
      ∀ s ⊆ d.P, (∀ p ∈ s, ∀ p' ∈ s, d.m p = d.m p' ∧ p ≡ p' [MOD d.H*T₀*T₁]) →
      (s.card:ℝ) / d.n ≤ A * weight d.H (c-b) / ((T₀:ℝ) * T₁.totient)

def Brun (α : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
    ∀ᶠ z : ℝ in atTop, ∀ d : Bin, d.ξ = ξ → z^α ≤ d.R →
      |(d.C:ℝ)| ≤ d.R * d.H * LargeModulus.scale z ^ 12 →
      (d.H:ℝ) ≤ d.R ^ (4/5:ℝ) → 0 < d.H → Int.gcd d.C d.H = 1 →
      ∃ b c : ℝ, b < c ∧ (d.H:ℝ) ≤ c-b ∧
        ξ * max (d.H:ℝ) (|(d.C:ℝ)|/d.R) ≤ c-b ∧
        (∀ p ∈ d.P, d.m p ∈ intervalUnits d.H b c) ∧ Fibres d z b c A

end SmallModulus

end PrimeCover.Sampling
