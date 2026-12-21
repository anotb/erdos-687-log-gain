/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.PolynomialLists
public import Upstream.LargeModulus
public import PrimeCover.LargeModulusTotal

@[expose] public section

/-! # Two remaining arithmetic estimates for polynomial lists

The large-modulus sieve is invoked here without hypotheses. For the
small-modulus case the input concerns individual samples before applying
the centered and positive moments. The inverse input concerns the two
untruncated lists, before the height cutoff or any stopping argument.
-/
noncomputable section
open Filter Finset
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Interior Boxes LargeModulus

/-- The constant A governing domination is fixed before the tolerance ζ
and the bin width. The cutoff C is uniform over all bins and assignments. -/
def SmallArithmetic : Prop :=
  ∀ K : ℕ, ∀ ε α : ℝ, 0 < ε → 0 < α →
    ∃ A : ℝ, 0 < A ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 →
      ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : ℝ in atTop, ∀ d : LargeModulus.Bin,
          z ^ α ≤ d.R → d.ξ = ξ → d.SmallInput C ζ A ε z K (transferPower K)

/-- One pair of inverse lists per box. No stopping choices and no height
cutoff enter here. The factor 1/2 allows room at the lower bin endpoint. -/
def InverseLists : Prop :=
  ∀ a : ℝ, 2 ≤ a → ∀ᶠ K : ℕ in atTop, ∀ δ σ : ℝ, 0 < δ → 0 < σ → σ < 1 →
    ∀ D α : ℝ, 1 ≤ D → 0 < α → α ≤ 1/400 →
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, ∀ hx : 0 < ξ, ξ ≤ ξ₀ →
      ∀ᶠ z : ℝ in atTop, ∀ hz : LargeAt K z, ∀ ht : w z < z,
        (w z)^((1/4:ℝ)) ≤ α * B z →
        ∀ f : ℕ → ℕ, ∀ U ∈ relevant hz ht hx D α,
          ∃ W : Window K a z ξ (α/2) f U, ∃ L J : RationalList, W.Inverse δ σ B₀ L J

theorem polynomial_of_inverse (hi : InverseLists) (hs : SmallArithmetic) :
    PolynomialLists := by
  intro a ha
  filter_upwards [hi a ha,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (12 * (9 : ℝ) ^ a + 4)] with K hI hK
  intro δ θ hδ hθ D α hD hα hα'
  have hα₂ : 0 < α / 2 := by positivity
  obtain ⟨σ,hσ,hσ',ht⟩ := Window.eventual_budget K hθ
  obtain ⟨B₀,hB,ξ₁,hξ₁,hIl⟩ := hI δ σ hδ hσ hσ' D α hD hα hα'
  obtain ⟨β,hβ,hbudget⟩ := ht B₀ hB
  obtain ⟨A,hA,hA'⟩ := hs K δ (α/2) hδ hα₂
  obtain ⟨ζ,hζ,hζ',hp⟩ := Window.eventual_pointwise input_sieve K hK hδ hβ hα₂ hA
  obtain ⟨ξ₂,hξ₂,hsmall⟩ := hA' ζ hζ hζ'
  refine ⟨min 1 (min ξ₁ ξ₂),lt_min zero_lt_one (lt_min hξ₁ hξ₂),?_⟩
  intro ξ hx hx'
  obtain ⟨hx₀,hx₁,hx₂⟩ := (and_congr_right fun _ => le_min_iff).mp (le_min_iff.mp hx')
  obtain ⟨C,hC,hsm⟩ := hsmall ξ hx hx₂
  refine ⟨C,hC,(pinPower K : ℝ)+1,by positivity,?_⟩
  have hlarge := LargeModulus.transfer K (transferPower K) hα₂ hx hx₀ hδ
  filter_upwards [hIl ξ hx hx₁,hbudget,hp ξ hx hx₀ hlarge,hsm,Window.eventual_length K B₀,
    tendsto_w_atTop.eventually_ge_atTop 2] with z hi hzbudget hpoint hsieve hl hw
  intro hz ht hs f U hu
  obtain ⟨W,L,J,hInv⟩ := hi hz ht hs f U hu
  have hR := (Real.rpow_pos_of_pos (zero_lt_one.trans hz.one_lt) (α/2)).trans_le W.lower
  have hh := hpoint W C (fun d hd he => hsieve d (W.lower.trans_eq hd.symm) he)
  refine polyAt_of_hard hw hC (L ∪ J) (hl L J hInv.basic hInv.pinned) ?_
  exact (Window.total_soft hz hR hx₀ hσ hβ hInv hh).trans
    (mul_le_mul_of_nonneg_right hzbudget (volume_nonneg U))

end PrimeCover.SieveTree.Frozen.Source
