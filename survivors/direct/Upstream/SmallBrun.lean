/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallBrun
public import OAI.NumberTheory.Jacobsthal.Estimates.SmallModelSourceScales
public import OAI.NumberTheory.Jacobsthal.Sieve.PrimeFibreBrunBound

@[expose] public section

/-! # Brun–Titchmarsh for the enlarged congruence modulus

OpenAI's prime-fibre geometry and sieve give the estimate before
normalization. Following the scale comparison in OpenAI's
`source_residue_fibre_bound`, the effective prime width is at least
R^(19/20). Here we allow an extra modulus up to Z², which includes
the congruences at sampled primes as well as the small-prime part.
The upper bound H ≤ R^(4/5) still leaves a length-to-modulus ratio
of at least R^(1/10).
-/
noncomputable section
open Finset Filter OAI.Erdos970
open ErdosInverseBoxHeight ErdosInverseEuler ErdosHyperbolaError ErdosVarianceSmallModel
open scoped Classical
namespace PrimeCover.Sampling.SmallModulus
open LargeModulus

variable {d : Bin} {p M T₀ T₁ : ℕ} {z A X R α ξ : ℝ}

private theorem prime_bin (hp : p ∈ d.P) :
    p.Prime ∧ d.R < (p:ℝ) ∧ (p:ℝ) ≤ (1+d.ξ)*d.R := by
  obtain ⟨h₁,h₂,h₃⟩ := d.hP p hp
  exact ⟨h₁,h₂,h₃.trans_eq (by ring)⟩

private theorem vertical_enclosure (hH : 0 < d.H) (hC : Int.gcd d.C d.H = 1)
    (hp : p ∈ d.P) :
    d.m p ∈ intervalUnits d.H (modelLeft d.R d.ξ d.C) (modelRight d.R d.ξ d.H d.C) := by
  have h := (prime_bin hp).2
  exact mem_intervalUnits.mpr
    ⟨moving_interval_enclosure _ _ _ _ _ _ (zero_lt_one.trans d.hR) d.hξ.le h.1 h.2
      (vertical_bounds hH hp), vertical_unit hC hp⟩

private theorem common_fibre (hH : 0 < d.H) {s : Finset ℕ} (hs : s ⊆ d.P)
    (h : ∀ p ∈ s, ∀ p' ∈ s, d.m p = d.m p' ∧ p ≡ p' [MOD M]) :
    ∃ m b : ℤ, s ⊆ residueFibre d.P d.H d.C m M b := by
  rcases s.eq_empty_or_nonempty with he | ⟨p₀,h₀⟩
  · exact ⟨0,0,he ▸ empty_subset _⟩
  refine ⟨d.m p₀,p₀,?_⟩
  intro p hp
  obtain ⟨he,hm⟩ := h p hp p₀ h₀
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨hs hp,?_⟩, Int.natCast_modEq_iff.mpr hm⟩
  rw [← he]
  exact vertical_bounds hH (hs hp)

private theorem modulus_size (hH : (d.H:ℝ) ≤ d.R ^ (4/5:ℝ))
    (hZ : sourceZ z ^ 2 ≤ d.R ^ (1/20:ℝ))
    (hT : (T₀:ℝ) * T₁ ≤ LargeModulus.scale z ^ 2) :
    ((d.H*T₀*T₁:ℕ):ℝ) ≤ d.R ^ (17/20:ℝ) := by
  have hr := zero_lt_one.trans d.hR
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
  refine (mul_le_mul hH (hT.trans hZ) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hr]
  norm_num

private theorem ratio_size (hH : 0 < d.H) (hZ : 1 ≤ sourceZ z)
    (hC : |(d.C:ℝ)| ≤ d.R * d.H * LargeModulus.scale z ^ 12) :
    totalScale d.R d.H d.C / d.H ≤ sourceZ z ^ 12 := by
  have hr := zero_lt_one.trans d.hR
  have hh : 0 < (d.H:ℝ) := Nat.cast_pos.mpr hH
  rw [div_le_iff₀ hh, totalScale, interceptScale, max_le_iff]
  constructor
  · exact le_mul_of_one_le_left hh.le (one_le_pow₀ hZ)
  · rw [div_le_iff₀ hr]
    exact hC.trans_eq (by unfold LargeModulus.scale sourceZ; ring)

private theorem fibre_length (hR : 1 < R) (hM : 0 < M) (hX : R^(19/20:ℝ) ≤ X)
    (hm : (M:ℝ) ≤ R^(17/20:ℝ)) :
    R^(1/10:ℝ) ≤ 5*X/(M:ℝ) ∧
      (1/10:ℝ)*Real.log R ≤ Real.log (5*X/(M:ℝ)) := by
  have hr := zero_lt_one.trans hR
  have h : R^(1/10:ℝ) ≤ 5*X/(M:ℝ) := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hM)).mpr
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
    rw [← Real.rpow_add hr,show (1:ℝ)/10 + 17/20 = 19/20 by norm_num]
    exact hX.trans (le_mul_of_one_le_left ((Real.rpow_nonneg hr.le _).trans hX) (by norm_num))
  exact ⟨h,by simpa only [Real.log_rpow hr] using Real.log_le_log (by positivity) h⟩

private theorem fibre_log_cost (hR : 1 < R) (hM : 0 < M) (hA : 0 < A) (hX : 0 < X)
    (hl : (1/10:ℝ)*Real.log R ≤ Real.log (5*X/(M:ℝ))) :
    A*(5*X)/((M.totient:ℝ)*Real.log (5*X/(M:ℝ))) ≤
      (50*A)*X/((M.totient:ℝ)*Real.log R) := by
  have hφ : 0 < (M.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
  have hlog := Real.log_pos hR
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hl hφ.le)).trans_eq ?_
  field_simp
  norm_num

/-- Uniform bound for every compatible prime fibre and every positive
pair of progression moduli with T₀ T₁ ≤ Z². -/
theorem brun (hα : 0 < α) : Brun α := by
  obtain ⟨A,B,hA,_,hBrun⟩ := residue_fibre_prime_bound
  refine ⟨32*(50*A),by positivity,?_⟩
  intro ξ hξ hξ'
  filter_upwards [source_prime_width_lower α ξ hα hξ hξ',
    source_Z_power_R α (1/20) 2 hα (by norm_num) (by decide),
    sourceZ_tendsto_atTop.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).comp
      (tendsto_rpow_atTop hα)).eventually_ge_atTop B] with z hw hz hZ hB
  intro d hd hR hC hh hH hcop
  subst ξ
  have hRp := zero_lt_one.trans d.hR
  have hHp : 0 < (d.H:ℝ) := Nat.cast_pos.mpr hH
  have hbase : B ≤ d.R ^ (1/10:ℝ) :=
    hB.trans (Real.rpow_le_rpow
      (Real.rpow_nonneg (zero_le_one.trans hz.1.le) _) hR (by norm_num))
  have hwide := hw.2 d.R _ _ hR hHp (ratio_size hH hZ hC)
  have hX := primeWidth_pos d.R d.ξ d.H d.C hRp d.hξ hHp
  have hlen := modelLength_bounds d.R d.ξ d.H d.C hRp hξ.le hξ' hHp
  let b := modelLeft d.R d.ξ d.C
  let c := modelRight d.R d.ξ d.H d.C
  have he : c-b = modelLength d.R d.ξ d.H d.C := add_sub_cancel_left ..
  have hY := hHp.trans_le hlen.1
  refine ⟨b,c,sub_pos.mp (he.symm ▸ hY),he.symm ▸ hlen.1,he.symm ▸ hlen.2,
    fun _ hp => vertical_enclosure hH hcop hp,?_⟩
  intro T₀ T₁ ht hu hdiv huH hsmall s hs hsame
  have hM : 0 < d.H*T₀*T₁ := Nat.mul_pos (Nat.mul_pos hH ht) hu
  have hc : (d.H*T₀).Coprime T₁ := huH.symm.mul_left (huH.symm.of_dvd_left hdiv)
  have hφ : (d.H*T₀*T₁).totient = T₀*d.H.totient*T₁.totient := by
    rw [Nat.totient_mul hc,source_totient_product d.H T₀ hdiv ht]
  obtain ⟨m,r,hsub⟩ := common_fibre hH hs hsame
  have hsize := modulus_size hh (hz.2 _ hR) hsmall
  have hcost := fibre_length d.hR hM hwide hsize
  have hcount := hBrun d.P d.R d.ξ d.H d.C m _ r hRp d.hξ d.hξ' hHp hM
    (hbase.trans hcost.1) (fun _ hp => prime_bin hp)
  rw [he]
  exact weighted_fibre hH ht hu hφ (by positivity) hY
    (small_model_area _ _ _ _ hRp d.hξ hHp)
    ((Nat.cast_le.mpr (card_le_card hsub)).trans
      (hcount.trans (fibre_log_cost d.hR hM hA hX hcost.2)))

end PrimeCover.Sampling.SmallModulus
