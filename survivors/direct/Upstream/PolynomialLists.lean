/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.BoundedLists

@[expose] public section

/-! # Polynomial lists before pruning -/
noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open SourceStopPredicate ActualBinOwners ErdosInverseAlignment
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Interior Boxes Stops

def PolyAt (d C θ : ℝ) (K : ℕ) (a z δ ξ : ℝ) (f : ℕ → ℕ) (U : Box) : Prop :=
  ∃ S : Finset ℚ, (S.card : ℝ) ≤ w z ^ d ∧
    (∀ v ∈ S, eligible (lengthAt a z) (w z) C v) ∧
    volume (uncovered K a z C δ ξ f U S) ≤ θ * volume U

def PolynomialLists : Prop :=
  ∀ a : ℝ, 2 ≤ a → ∀ᶠ K : ℕ in atTop, ∀ δ θ : ℝ, 0 < δ → 0 < θ →
    ∀ D α : ℝ, 1 ≤ D → 0 < α → α ≤ 1/400 →
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, ∀ hx : 0 < ξ, ξ ≤ ξ₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℝ, 0 < d ∧ ∀ᶠ z : ℝ in atTop, ∀ hz : LargeAt K z,
        ∀ ht : w z < z, (w z)^((1/4:ℝ)) ≤ α * B z →
        ∀ f : ℕ → ℕ, ∀ U ∈ relevant hz ht hx D α, PolyAt d C θ K a z δ ξ f U

def rationalOf (v : ℤ × ℕ) : ℚ :=
  if h : 0 < v.2 ∧ v.1.natAbs.Coprime v.2 then
    Rat.mk' v.1 v.2 h.1.ne' h.2
  else 0

theorem rationalOf_witness {z C a : ℝ} {f : ℕ → ℕ} {v : ℤ × ℕ} {ps : Word}
    (hw : 2 ≤ w z) (hC : 0 ≤ C) (h : witness a z C f v ps) :
    eligible (lengthAt a z) (w z) C (rationalOf v) ∧ agrees z C f (rationalOf v) ps := by
  obtain ⟨hd,hg,hden,hnum,hal⟩ := h
  have hw' : 1 < w z := by linarith
  have hpos := zero_lt_one.trans hw'
  rw [rationalOf, dite_eq_left (show 0 < v.2 ∧ v.1.natAbs.Coprime v.2 from ⟨hd,hg⟩)]
  refine ⟨⟨hden,?_⟩,?_⟩
  · change (v.1.natAbs : ℝ) ≤ _
    rw [Nat.cast_natAbs, Int.cast_abs, Real.rpow_add hpos, Real.rpow_two]
    have h₂ : 2 ≤ w z ^ 2 := by nlinarith
    have ht : 0 ≤ (lengthAt a z : ℝ) * w z ^ C := by positivity
    nlinarith only [hnum, mul_le_mul_of_nonneg_left h₂ ht]
  · intro p hp hh
    rw [aligns_iff_modEq]
    have hl := (lt_div_iff₀ (Real.log_pos hw')).mp hh
    have hpp : (0 : ℝ) < p := by
      by_contra! h₀
      have hzero := le_antisymm h₀ (Nat.cast_nonneg (α := ℝ) p)
      rw [hzero, Real.log_zero] at hl
      exact hl.not_ge (mul_nonneg hC (Real.log_pos hw').le)
    have hbig : w z ^ C < (p : ℝ) := by
      apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hpos C) hpp).mp
      rw [Real.log_rpow hpos]
      exact hl
    exact (Int.modEq_iff_dvd.mpr (hal p hp hbig)).symm

theorem polyAt_of_hard {d C θ a z δ ξ : ℝ} {K : ℕ} {U : Box} {f : ℕ → ℕ}
    (hw : 2 ≤ w z) (hC : 0 ≤ C) (L : Finset (ℤ × ℕ)) (hc : (L.card : ℝ) ≤ w z ^ d)
    (hv : volume (U.filter fun ps => signal K a z δ ξ f ps ∧ ¬hard a z C f L ps) ≤
      θ * volume U) :
    PolyAt d C θ K a z δ ξ f U := by
  let S := (L.image rationalOf).filter (eligible (lengthAt a z) (w z) C)
  refine ⟨S, (Nat.cast_le.mpr ((card_filter_le _ _).trans card_image_le)).trans hc,
    (fun _ h => (mem_filter.mp h).2), (Boxes.mono ?_).trans hv⟩
  intro ps hp
  obtain ⟨hp,hg,hn⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,hg,?_⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨he,ha⟩ := rationalOf_witness hw hC h
  exact hn ⟨_, mem_filter.mpr ⟨mem_image_of_mem rationalOf hv,he⟩, ha⟩

end PrimeCover.SieveTree.Frozen.Source
