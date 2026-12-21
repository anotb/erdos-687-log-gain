/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusBrun

@[expose] public section

/-! # Vertical coordinates and normalization of a single prime fibre

The coordinate m is the exact quotient obtained in the congruence
substitution p m = C + H k with 0 ≤ k < p. The normalization below uses
the full prime-bin population, even for fibres of a filtered subfamily.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling.SmallModulus
open LargeModulus

variable {d : Bin} {p T₀ T₁ : ℕ} {A X Y N : ℝ}

theorem vertical_bounds (hH : 0 < d.H) (hp : p ∈ d.P) :
    (d.C:ℝ)/p ≤ (d.m p:ℝ) ∧ (d.m p:ℝ) < (d.C:ℝ)/p + d.H := by
  have hpp : 0 < (p:ℝ) := Nat.cast_pos.mpr (d.hP p hp).1.pos
  have he : (p:ℝ)*d.m p = (d.C:ℝ) + d.H*(d.k p:ℝ) := by
    exact_mod_cast (d.hk p hp).2
  have hk : (d.k p : ℝ) < p := Nat.cast_lt.mpr (d.hk p hp).1
  have hpos : 0 < (d.H : ℝ) := Nat.cast_pos.mpr hH
  constructor
  · exact (div_le_iff₀ hpp).mpr (by nlinarith [mul_nonneg hpos.le (Nat.cast_nonneg (α := ℝ) (d.k p))])
  · rw [← sub_lt_iff_lt_add, lt_div_iff₀ hpp]
    nlinarith [mul_lt_mul_of_pos_left hk hpos]

theorem vertical_unit (hC : Int.gcd d.C d.H = 1) (hp : p ∈ d.P) :
    d.H.Coprime (d.m p).natAbs := by
  apply Nat.coprime_of_dvd
  intro t ht htH htm
  have hm := dvd_mul_of_dvd_right (Int.natCast_dvd.mpr htm) (p : ℤ)
  have hH := dvd_mul_of_dvd_left (show (t:ℤ) ∣ (d.H:ℤ) by exact_mod_cast htH) (d.k p : ℤ)
  have hsub := dvd_sub hm hH
  rw [(d.hk p hp).2, add_sub_cancel_right] at hsub
  have hdiv := Nat.dvd_gcd (Int.natCast_dvd.mp hsub) htH
  rw [show Nat.gcd d.C.natAbs d.H = 1 by simpa only [Int.gcd_def,Int.natAbs_natCast] using hC]
    at hdiv
  exact ht.not_dvd_one hdiv

/-- Area times the prime-bin normalization contributes the absolute factor
32. The modulus T₀ has no new prime factors, whereas T₁ is coprime to H. -/
theorem weighted_fibre (hH : 0 < d.H) (ht : 0 < T₀) (hu : 0 < T₁)
    (hφ : (d.H*T₀*T₁).totient = T₀*d.H.totient*T₁.totient)
    (hA : 0 < A) (hy : 0 < Y) (harea : X*Y ≤ 2*d.ξ*d.R*d.H)
    (hcount : N ≤ A*X/(((d.H*T₀*T₁).totient:ℝ)*Real.log d.R)) :
    N/d.n ≤ 32*A*weight d.H Y / ((T₀:ℝ)*T₁.totient) := by
  have hl := Real.log_pos d.hR
  have hn := d.n_pos
  have hh : 0 < (d.H:ℝ) := Nat.cast_pos.mpr hH
  have hφH : 0 < (d.H.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hH)
  have hφ₁ : 0 < (T₁.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hu)
  have hpop := (div_le_iff₀ (show 0 < 16*Real.log d.R by positivity)).mp d.hn
  have hwidth : X*Y ≤ 32*d.n*Real.log d.R*d.H := by
    nlinarith only [harea,mul_le_mul_of_nonneg_right hpop hh.le]
  apply (div_le_iff₀ hn).mpr
  refine hcount.trans ?_
  rw [hφ,Nat.cast_mul,Nat.cast_mul,weight]
  field_simp
  nlinarith only [hwidth,mul_le_mul_of_nonneg_left hwidth hA.le]

end PrimeCover.Sampling.SmallModulus
