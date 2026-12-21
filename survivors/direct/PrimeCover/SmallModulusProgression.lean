/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusAffine

@[expose] public section

/-! # Removing the extra prescribed progression before applying the sieve

For d coprime to H we choose a shift T divisible by H in the required
class modulo d. The substitution t = T + d k preserves coprimality
with H and transports every forbidden set bijectively when d is a unit.
This allows the original coprime-interval sieve to be reused directly.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open LargeModulus

variable {B Q : Finset ℕ} {H d p : ℕ} {v : ℕ}

def intervalUnits (H : ℕ) (b c : ℝ) : Finset ℤ :=
  (Ico ⌈b⌉ ⌈c⌉).filter fun t => H.Coprime t.natAbs

def sifted (H : ℕ) (b c : ℝ) (B : Finset ℕ) (J : Exclusions) : Finset ℤ :=
  (intervalUnits H b c).filter fun t => ∀ p ∈ B, (t:ZMod p) ∉ J p

def transport (d : ℕ) (T : ℤ) (J : Exclusions) (p : ℕ) : Finset (ZMod p) :=
  (J p).image fun x => (↑(row d p)⁻¹ : ZMod p) * (x - T)

theorem mem_intervalUnits {H : ℕ} {t : ℤ} {b c : ℝ} :
    t ∈ intervalUnits H b c ↔ (b ≤ t ∧ (t:ℝ) < c) ∧ H.Coprime t.natAbs := by
  rw [intervalUnits, mem_filter, mem_Ico, Int.ceil_le, Int.lt_ceil]

theorem transport_card (d : ℕ) (T : ℤ) (J : Exclusions) (p : ℕ) :
    (transport d T J p).card = (J p).card := by
  unfold transport
  refine card_image_iff.mpr fun x _ y _ h => ?_
  exact sub_left_injective (((row d p)⁻¹).mul_right_inj.mp h)

theorem transport_mem (hd : d.Coprime p) (T k : ℤ) (J : Exclusions) :
    (k:ZMod p) ∈ transport d T J p ↔ ((T + d*k : ℤ):ZMod p) ∈ J p := by
  rw [transport, mem_image]
  push_cast
  constructor
  · rintro ⟨x,hx,heq⟩
    rw [← heq, ← coe_row hd, Units.mul_inv_cancel_left, add_sub_cancel]
    exact hx
  · intro h
    refine ⟨_,h,?_⟩
    rw [add_sub_cancel_left, ← coe_row hd, Units.inv_mul_cancel_left]

theorem shift_unit (h : H.Coprime d) (u k : ℤ) :
    H.Coprime ((H:ℤ)*u + d*k).natAbs ↔ H.Coprime k.natAbs := by
  have hh : (H:ℤ).gcd ((H:ℤ)*u + d*k) = H.gcd (d*k.natAbs) := by
    rw [add_comm, mul_comm (H:ℤ) u, Int.gcd_add_mul_right_right, Int.gcd_eq_natAbs,
      Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast] at hh
  change (H.gcd _ = 1) ↔ _
  rw [hh]
  exact (Nat.coprime_mul_iff_right.trans (and_iff_right h))

theorem progression_card (hd : 0 < d) (hc : H.Coprime d)
    (hb : ∀ p ∈ B, d.Coprime p) (J : Exclusions) (v : ℕ) (b c : ℝ) :
    ∃ T : ℤ, ((intervalUnits H b c).filter (fun t =>
      (∀ p ∈ B, (t:ZMod p) ∉ J p) ∧ t ≡ (v:ℤ) [ZMOD ↑d])).card =
      (sifted H ((b-T)/d) ((c-T)/d) B (transport d T J)).card := by
  obtain ⟨a,ha⟩ := Int.mod_coprime hc
  let u := a*(v:ℤ)
  let T := (H:ℤ)*u
  have ht : T ≡ (v:ℤ) [ZMOD ↑d] := by
    unfold T u
    rw [← mul_assoc]
    simpa using ha.mul_right (v:ℤ)
  have hd₀ : (0:ℝ) < d := by exact_mod_cast hd
  have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  let g := fun k : ℤ => T + d*k
  let A := (intervalUnits H b c).filter fun t =>
    (∀ p ∈ B, (t:ZMod p) ∉ J p) ∧ t ≡ (v:ℤ) [ZMOD ↑d]
  let D := sifted H ((b-T)/d) ((c-T)/d) B (transport d T J)
  have he (k : ℤ) : k ∈ D ↔ g k ∈ A := by
    have hmem : k ∈ intervalUnits H ((b-T)/d) ((c-T)/d) ↔
        g k ∈ intervalUnits H b c := by
      rw [mem_intervalUnits, mem_intervalUnits, div_le_iff₀ hd₀, lt_div_iff₀ hd₀]
      refine and_congr ?_ (shift_unit hc u k).symm
      unfold g
      push_cast
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    have hmod : g k ≡ (v:ℤ) [ZMOD ↑d] := Int.modEq_add_fac_self.trans ht
    unfold D A
    rw [sifted, mem_filter, hmem, mem_filter, and_iff_left hmod]
    exact and_congr_right fun _ => forall_congr' fun p =>
      forall_congr' fun h => not_congr (transport_mem (hb p h) T k J)
  refine ⟨T, Eq.symm (card_bij (s := D) (t := A) (fun k _ => g k)
    (fun k hk => (he k).mp hk) ?_ ?_)⟩
  · intro k _ j _ h
    exact mul_left_cancel₀ hd' (add_left_cancel h)
  · intro t ht'
    obtain ⟨k,hk⟩ := (ht.trans (mem_filter.mp ht').2.2.symm).dvd
    have hg : g k = t := by unfold g; linarith
    exact ⟨k,(he k).mpr (hg.symm ▸ ht'),hg⟩

theorem progression_reduce (hq : ∀ p ∈ Q, p.Prime)
    (hc : ∀ p ∈ Q, H.Coprime p) (hb : ∀ p ∈ B, p.Prime)
    (hd : Disjoint B Q) (J : Exclusions) (v : ℕ) (b c : ℝ) :
    ∃ b' c' : ℝ, ∃ J' : Exclusions,
      c' - b' = (c-b) / modulusProd Q ∧
      (∀ p, (J' p).card = (J p).card) ∧
      (progression (intervalUnits H b c) B Q J v).card = (sifted H b' c' B J').card := by
  let d := ∏ p ∈ Q, p
  have hd₀ : 0 < d := prod_pos fun p h => (hq p h).pos
  have hH : H.Coprime d := Nat.coprime_prod_right_iff.mpr hc
  have hB (p) (h : p ∈ B) : d.Coprime p := by
    refine Nat.Coprime.symm (Nat.coprime_prod_right_iff.mpr fun q hq' => ?_)
    exact (Nat.coprime_primes (hb p h) (hq q hq')).mpr fun e =>
      disjoint_left.mp hd h (e.symm ▸ hq')
  obtain ⟨T,hT⟩ := progression_card hd₀ hH hB J v b c
  refine ⟨(b-T)/d,(c-T)/d,transport d T J,?_,transport_card _ _ _,hT⟩
  rw [← sub_div, sub_sub_sub_cancel_right, show (d:ℝ) = modulusProd Q from Nat.cast_prod _ _]

end SmallModulus

end PrimeCover.Sampling
