/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusBrun

@[expose] public section

/-! # Small-modulus hit coordinates and their prime fibres

At a prime i not dividing H, multiply the hit equation by H and use
p m = C + H k. This gives a formula for m + H j in terms of the
unit row of p alone. At i dividing H use the original hit equation.
No cancellation of a non-unit denominator is made.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open LargeModulus

variable {d : Bin} {p p' i H a b : ℕ} {T : Finset ℕ}

def singular (H : ℕ) (T : Finset ℕ) := T.filter fun i => i ∣ H
def rad (T : Finset ℕ) := ∏ i ∈ T, i
def units (b : ℕ) := (range b).filter fun r => b.Coprime r

theorem cast_rad (T : Finset ℕ) : (rad T:ℝ) = modulusProd T := Nat.cast_prod _ _
theorem rad_pos (hp : ∀ i ∈ T, i.Prime) : 0 < rad T := prod_pos fun i h => (hp i h).pos
theorem dvd_rad (hi : i ∈ T) : i ∣ rad T := dvd_prod_of_mem id hi
theorem singular_sub (H : ℕ) (T : Finset ℕ) : singular H T ⊆ T := filter_subset _ _

theorem rad_dvd (hh : 0 < H) (hp : ∀ i ∈ T, i.Prime) (hd : ∀ i ∈ T, i ∣ H) :
    rad T ∣ H := by
  have ht : T ⊆ H.primeFactors := fun i hi =>
    Nat.mem_primeFactors.mpr ⟨hp i hi,hd i hi,hh.ne'⟩
  exact (prod_dvd_prod_of_subset _ _ id ht).trans (Nat.prod_primeFactors_dvd H)

theorem regular_coprime (hp : ∀ i ∈ T, i.Prime)
    (hi : i ∈ T \ singular H T) : H.Coprime i := by
  obtain ⟨hi,h⟩ := mem_sdiff.mp hi
  exact ((hp i hi).coprime_iff_not_dvd.mpr fun hd => h (mem_filter.mpr ⟨hi,hd⟩)).symm

theorem card_units (b : ℕ) : (units b).card = b.totient := rfl

theorem units_nonempty (hb : 0 < b) : (units b).Nonempty :=
  card_pos.mp (Nat.totient_pos.mpr hb)

theorem residue_unit (hb : 0 < b) (h : p.Coprime b) : p % b ∈ units b := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hb), Nat.Coprime.symm ?_⟩
  exact (Nat.gcd_rec b p).symm.trans h.symm.gcd_eq_one

theorem bin_coprime (hp : p ∈ d.P) (hi : i.Prime) (hr : (i:ℝ) ≤ d.R) :
    p.Coprime i := by
  refine (Nat.coprime_primes (d.hP p hp).1 hi).mpr ?_
  exact fun he => (hr.trans_lt (d.hP p hp).2.1).ne (congrArg Nat.cast he.symm)

theorem input_lt (d : Bin) (p : ℕ) (hi : i.Prime) : d.input p i < i := by
  let _ : NeZero i := ⟨hi.ne_zero⟩
  exact ZMod.val_lt _

theorem hit_identity (d : Bin) (hi : i.Prime) (hc : (d.q*p).Coprime i) :
    ((d.q:ZMod i)*p) * d.input p i =
      d.f i - (d.b₀:ZMod i) - d.q * d.k p := by
  let _ : NeZero i := ⟨hi.ne_zero⟩
  rw [Bin.input, hit, ZMod.natCast_zmod_val, ← Nat.cast_mul, ← coe_row hc,
    Units.mul_inv_cancel_left]
  push_cast
  ring

def offset (d : Bin) (r : ℕ) : Offsets :=
  fun i => (↑(row (d.q*r) i)⁻¹ : ZMod i) *
    (d.H * ((d.f i:ZMod i) - d.b₀) + d.q * d.C)

theorem input_regular (hp : p ∈ d.P) (hi : i.Prime)
    (hr : (i:ℝ) ≤ d.R) (hq : d.q.Coprime i) (hH : d.H.Coprime i)
    (hb : 0 < b) (hpb : p.Coprime b) (hid : i ∣ b) :
    d.input p i = decode d.H (offset d (p % b)) (d.m p) i := by
  have hip := bin_coprime hp hi hr
  have hpi : (p % b).Coprime i :=
    (mem_filter.mp (residue_unit hb hpb)).2.symm.of_dvd_right hid
  have hrow : (row (d.q * (p % b)) i : ZMod i) = (d.q:ZMod i) * p := by
    rw [coe_row (hq.mul_left hpi), Nat.cast_mul,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq p b).of_dvd hid)]
  have hm := congrArg (fun t : ℤ => (t:ZMod i)) (d.hk p hp).2
  push_cast at hm
  have hhit := hit_identity d hi (hq.mul_left hip)
  symm
  rw [decode_iff hH hi (input_lt d p hi)]
  apply (row (d.q * (p % b)) i).mul_right_inj.mp
  unfold offset
  rw [mul_sub, Units.mul_inv_cancel_left, hrow]
  linear_combination (d.H:ZMod i) * hhit + (d.q:ZMod i) * hm

theorem kernel_congr (hp : p ∈ d.P) (hp' : p' ∈ d.P) (hunit : d.H.Coprime (d.m p).natAbs)
    (he : d.m p = d.m p') (ha : a ∣ d.H)
    (hk : d.k p ≡ d.k p' [MOD a]) : p ≡ p' [MOD d.H * a] := by
  have hu : IsCoprime ((d.H*a:ℕ):ℤ) (d.m p) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact (hunit.mul_left (hunit.of_dvd_left ha)).gcd_eq_one
  have h : (p:ℤ) * d.m p ≡ (p':ℤ) * d.m p [ZMOD ↑(d.H*a:ℕ)] := by
    rw [(d.hk p hp).2, he, (d.hk p' hp').2, Nat.cast_mul]
    exact ((Int.natCast_modEq_iff.mpr hk).mul_left').add_left _
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  exact hu.dvd_of_dvd_mul_right (by rw [sub_mul]; exact h.dvd)

theorem kernel_singular (hp : p ∈ d.P) (hp' : p' ∈ d.P)
    (hunit : d.H.Coprime (d.m p).natAbs) (he : d.m p = d.m p')
    (hi : i.Prime) (hr : (i:ℝ) ≤ d.R) (hq : d.q.Coprime i)
    (hid : i ∣ d.H) (hh : d.input p i = d.input p' i) :
    d.k p ≡ d.k p' [MOD i] := by
  have hpp := kernel_congr hp hp' hunit he (one_dvd _) (by simp [Nat.ModEq, Nat.mod_one])
  rw [mul_one] at hpp
  have hpz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hpp.of_dvd hid)
  have h₁ := hit_identity d hi (hq.mul_left (bin_coprime hp hi hr))
  have h₂ := hit_identity d hi (hq.mul_left (bin_coprime hp' hi hr))
  rw [hh, hpz, h₂] at h₁
  rw [← ZMod.natCast_eq_natCast_iff]
  exact (row d.q i).mul_right_inj.mp (by rw [coe_row hq]; exact sub_right_injective h₁.symm)

theorem fibre_congr (hp : p ∈ d.P) (hp' : p' ∈ d.P)
    (hunit : d.H.Coprime (d.m p).natAbs) (he : d.m p = d.m p')
    (ha : rad T ∣ d.H) (hb : b.Coprime d.H)
    (hel : d.Eligible T) (heq : ∀ i ∈ T, d.input p i = d.input p' i)
    (hmod : p % b = p' % b) : p ≡ p' [MOD d.H * rad T * b] := by
  have hab := hb.symm.mul_left (hb.symm.of_dvd_left ha)
  refine (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨?_, hmod⟩
  refine kernel_congr hp hp' hunit he ha (NullModel.modEq_prod (fun i hi => (hel i hi).1)
    (fun i hi => ?_))
  obtain ⟨hi',hr,hq⟩ := hel i hi
  exact kernel_singular hp hp' hunit he hi' hr hq ((dvd_rad hi).trans ha) (heq i hi)

end SmallModulus

end PrimeCover.Sampling
