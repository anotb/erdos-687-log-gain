/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Owners
public import OAI.NumberTheory.Jacobsthal.Paths.WrongOwnerBoxMass

@[expose] public section

/-! # The total alignment share of a polynomial list in a search bin

The determinant estimate from OpenAI's WrongOwnerBoxMass is applied
before choosing an owner. It holds for every pair of distinct eligible
rationals. A second-moment charge then controls the sum of the shares.
-/

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open PrimeBinAlignmentMass ActualBinOwners OwnerUniquenessFinite OwnerSearchBounds
open ErdosInversePrimeBin ErdosInverseAlignment WrongOwnerSearchTail WrongOwnerFraction
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source

local notation "binMass" => PrimeBinAlignmentMass.mass

/-- Normalized reciprocal mass of the primes admitting a single candidate. -/
def share (E : Finset ℕ) (a : ℕ → ℤ) (q : ℚ) : ℝ :=
  binMass (E.filter (aligns a q)) / binMass E

theorem share_nonneg (E : Finset ℕ) (a : ℕ → ℤ) (q : ℚ) : 0 ≤ share E a q :=
  div_nonneg (mass_nonnegative _) (mass_nonnegative _)

/-- The pair bound in OpenAI's wrong-owner argument uses only eligibility. -/
private theorem pair_mass {Y b Cs R ξ : ℝ} (hY : 0 ≤ Y) (hb : 1 < b)
    (hCs : 0 ≤ Cs) (hlarge : 2*Cs+3 ≤ b) (hup : Y ≤ Real.exp (b^2))
    (hR : 1 < R) (hx : 0 ≤ ξ) (a : ℕ → ℤ) {q r : ℚ} (hne : q ≠ r)
    (hq : eligible Y b Cs q) (hr : eligible Y b Cs r) :
    binMass (commonAligners (primeBin R ξ) a q r) ≤ 2*b^2/(R*Real.log R) := by
  have hd := (eligible_determinant_height hY hb q r hq hr).trans
    (height_exp_square hY hb.le hCs hlarge hup)
  have hRp := zero_lt_one.trans hR
  have hlog := Real.log_pos hR
  have hheight : ((determinant q r).natAbs:ℝ) ≤ R^(2*b^2/Real.log R) := by
    have hh : R^(2*b^2/Real.log R) = Real.exp (2*b^2) := by
      rw [Real.rpow_def_of_pos hRp]
      congr 1
      field_simp [hlog.ne']
    rwa [hh]
  have hp : ∀ p ∈ primeBin R ξ, p.Prime := fun p h => ((mem_primeBin hRp.le hx p).mp h).1
  have hge : ∀ p ∈ primeBin R ξ, R^(1:ℝ) ≤ (p:ℝ) := by
    intro p h
    rw [Real.rpow_one]
    exact ((mem_primeBin hRp.le hx p).mp h).2.1.le
  have hc := common_primes_power_height_bound (primeBin R ξ) a hne hp hR
    (by norm_num : (0:ℝ)<1) hge hheight
  rw [div_one] at hc
  calc
    _ ≤ ((commonAligners (primeBin R ξ) a q r).card:ℝ)/R :=
      (subset_mass_bounds hRp hx _ (filter_subset _ _)).2
    _ ≤ (2*b^2/Real.log R)/R := div_le_div_of_nonneg_right hc hRp.le
    _ = _ := by rw [div_div, mul_comm (Real.log R) R]

private theorem sum_share (E : Finset ℕ) (hE : 0 < binMass E) (a : ℕ → ℤ)
    (Q : Finset ℚ) {δ : ℝ}
    (hpair : ∀ q ∈ Q, ∀ r ∈ Q, r ≠ q → binMass (commonAligners E a q r) ≤ δ * binMass E) :
    (∑ q ∈ Q, share E a q) ≤ 1 + Q.card * ((Q.card - 1 : ℕ) : ℝ) * δ := by
  let A : ℚ → Finset ℕ := fun q => E.filter (aligns a q)
  let μ : ℕ → ℝ := fun p => (p:ℝ)⁻¹ / binMass E
  have ht : ∑ p ∈ E, μ p = 1 := by
    dsimp only [μ]
    rw [← sum_div]
    exact div_self hE.ne'
  have hsum (q : ℚ) : share E a q = ∑ p ∈ E, if p ∈ A q then μ p else 0 := by
    rw [← sum_filter]
    have he : E.filter (fun p => p ∈ A q) = E.filter (aligns a q) := by
      ext p
      simp [A]
    rw [he]
    dsimp only [μ]
    rw [← sum_div]
    rfl
  simp_rw [hsum]
  apply Owners.total_alignment_le _ _ _ _ (fun p _ => div_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg _)) hE.le) ht
  intro q hq r hr hne
  rw [← sum_filter]
  have he : E.filter (fun p => p ∈ A q ∧ p ∈ A r) = commonAligners E a q r := by
    ext p
    simp [A, commonAligners]
    tauto
  rw [he]
  rw [← sum_div]
  exact (div_le_iff₀ hE).mpr (hpair q hq r hr hne)

theorem eventual_search_share {Cs τ d : ℝ} (hCs : 0 ≤ Cs) (hτ : 0 < τ) (hd : 0 < d) :
    ∀ᶠ b : ℝ in atTop, ∀ Y R ξ : ℝ, 0 ≤ Y → Y ≤ Real.exp (b^2) →
      b^(b^((1/4:ℝ))) ≤ R → τ ≤ ξ → ξ ≤ 1 →
      ∀ (a : ℕ → ℤ) (Q : Finset ℚ), (Q.card:ℝ) ≤ b ^ d → (∀ q ∈ Q, eligible Y b Cs q) →
      0 < binMass (primeBin R ξ) ∧ (∑ q ∈ Q, share (primeBin R ξ) a q) ≤ 2 := by
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (uniform_bin_mass_lower hτ)
  have hquarter : ∀ᶠ b : ℝ in atTop, 4 ≤ b^((1/4:ℝ)) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop 4
  filter_upwards [search_fraction_factor hτ (show 0 < 2*d by positivity),
    eventually_ge_atTop (2:ℝ), eventually_ge_atTop R₀, eventually_ge_atTop (2*Cs+3),
    hquarter] with b hfactor hb2 hbR hbCs hbPow
  intro Y R ξ hY hup hsearch hx hx1 a Q hc hQ
  have hb : 1 < b := by linarith
  have hb0 := zero_lt_one.trans hb
  have hRlarge : R₀ ≤ R := hbR.trans ((le_fourth hb.le).trans
    (search_ge_fourth hb.le hbPow hsearch))
  have hR : 1 < R := by linarith [(hR₀ R hRlarge).1]
  have hRp := zero_lt_one.trans hR
  have hlog := Real.log_pos hR
  have hlo := (hR₀ R hRlarge).2 ξ hx hx1
  have hmass : 0 < binMass (primeBin R ξ) := lt_of_lt_of_le (by positivity) hlo
  refine ⟨hmass, (sum_share _ hmass a Q (δ := b^(-(2*d))) ?_).trans ?_⟩
  · intro q hq r hr hne
    have hm := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 16*b^2/(τ*R) by positivity)
    have he : (16*b^2/(τ*R))*(τ/(8*Real.log R)) = 2*b^2/(R*Real.log R) := by
      field_simp
      norm_num
    rw [he] at hm
    exact (pair_mass hY hb hCs hbCs hup hR (hτ.le.trans hx) a (Ne.symm hne)
      (hQ q hq) (hQ r hr)).trans (hm.trans
        (mul_le_mul_of_nonneg_right (hfactor R hsearch) hmass.le))
  · have hcard : ((Q.card - 1 : ℕ) : ℝ) ≤ b ^ d :=
      (Nat.cast_le.mpr (Nat.sub_le Q.card 1)).trans hc
    have hpow : b ^ (2*d) = b^d*b^d := by rw [two_mul,Real.rpow_add hb0]
    rw [Real.rpow_neg hb0.le, hpow, ← div_eq_mul_inv]
    have hle := (div_le_one (show 0 < b^d*b^d by positivity)).mpr
      (mul_le_mul hc hcard (by positivity) (by positivity))
    linarith

end PrimeCover.SieveTree.Frozen.Source
