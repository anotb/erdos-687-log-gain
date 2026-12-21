/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulus
public import PrimeCover.FrozenCells

@[expose] public section

/-! # Cutting off the rational height and counting candidate pins -/
noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus
open Sampling SieveTree SieveTree.Frozen SieveTree.Boxes
open scoped Classical

variable {f : ℕ → ℕ} {a z C R ξ : ℝ} {p q K D N m : ℕ} {A : ℤ} {ps : List ℕ}
  {u v t : Node} {S T : Finset ℕ}

def height (R : ℝ) (q : ℕ) (f : ℕ → ℕ) (A : ℤ) (D : ℕ) : ℝ :=
  max ((D * exceptionalFactor f A D q : ℕ) : ℝ) (|(numerator f A D q : ℝ)| / R)

theorem height_witness (hw : 1 < w z) (hp : p.Prime) (hq : Squarefree q)
    (he : ps.prod = p * q) (hps : ∀ i ∈ ps, i.Prime) (hsize : p * q ≤ lengthAt a z)
    (hR : 0 < R) (hRp : R ≤ p) (hD : 0 < D) (hr : Int.gcd A D = 1)
    (hal : aligns f A D p) (h : height R q f A D ≤ w z ^ C) :
    witness a z C f (A,D) ps := by
  have hqE : 0 < exceptionalFactor f A D q := Nat.pos_of_ne_zero fun h0 =>
    hq.ne_zero ((factors_mul f A D hq).symm.trans (by rw [h0,mul_zero]))
  have hqA : (alignedFactor f A D q : ℝ) ≤ q :=
    Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hq.ne_zero) (alignedFactor_dvd _ _ _ _))
  obtain ⟨hH,hc⟩ := max_le_iff.mp h
  have hden := (Nat.cast_le.mpr (Nat.le_mul_of_pos_right D hqE)).trans hH
  have hE := (Nat.cast_le.mpr (Nat.le_mul_of_pos_left (exceptionalFactor f A D q) hD)).trans hH
  have hcop : A.natAbs.Coprime D := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast] at hr
    exact hr
  refine ⟨hD,hcop,hden,?_,?_⟩
  · have hN : (p : ℝ) * q ≤ lengthAt a z := by exact_mod_cast hsize
    have hN' : (q : ℝ) ≤ lengthAt a z :=
      Nat.cast_le.mpr ((Nat.le_mul_of_pos_left q hp.pos).trans hsize)
    have hb : (rep f q : ℝ) ≤ lengthAt a z := (Nat.cast_le.mpr (rep_spec f hq).upper).trans hN'
    have hsig : (D : ℝ) * rep f q - A =
        alignedFactor f A D q * (numerator f A D q : ℝ) := by exact_mod_cast numerator_spec f A D q
    have hc' := (div_le_iff₀ hR).mp hc
    have hpos := Real.rpow_pos_of_pos (zero_lt_one.trans hw) C
    have h₁ := mul_le_mul hden hb (Nat.cast_nonneg _) hpos.le
    have h₂ := (mul_le_mul hqA hc' (abs_nonneg _) (Nat.cast_nonneg _)).trans
      (show (q : ℝ) * (w z ^ C * R) ≤ w z ^ C * lengthAt a z by
        nlinarith only [mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hRp (Nat.cast_nonneg (α := ℝ) q)).trans hN) hpos.le])
    have h := abs_sub ((D : ℝ) * rep f q) (alignedFactor f A D q * (numerator f A D q : ℝ))
    rw [show (D : ℝ) * rep f q - alignedFactor f A D q * (numerator f A D q : ℝ) = A by
      linarith only [hsig], abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (rep f q)), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (alignedFactor f A D q))] at h
    change |(A : ℝ)| ≤ _
    linarith only [h₁,h₂,h]
  · intro i hi hbig
    have hip := hps i hi
    have hd : i ∣ p*q := he ▸ List.dvd_prod hi
    have ha : aligns f A D i := by
      rcases hip.dvd_mul.mp hd with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hip hp).mp h]
        exact hal
      by_contra hn
      have hm : i ∈ q.primeFactors.filter fun i => ¬aligns f A D i :=
        mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hip,h,hq.ne_zero⟩,hn⟩
      have hd' : i ∣ exceptionalFactor f A D q := dvd_prod_of_mem id hm
      exact hbig.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd hqE hd')).trans hE)
    exact Int.modEq_iff_dvd.mp (Int.ModEq.symm ha)

theorem bracket_prod (hz : LargeAt K z) (hb : Bracket f z ξ K N u v t) :
    v.path.prod ≤ N := by
  have hp := (hb.middle.safe hz).prod_pos
  have h := (one_le_pow₀ hz.one_lt_w.le).trans (hb.lower_length.trans (hb.lengths hz).1)
  exact Nat.cast_le.mp ((one_le_div (Nat.cast_pos.mpr hp)).mp h)

def allPins (z : ℝ) (K : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 ⌊w z ^ (K + 2)⌋₊).image Nat.primeFactors

theorem allPins_card (hz : LargeAt K z) : ((allPins z K).card : ℝ) ≤ w z ^ (K + 2) := by
  unfold allPins
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (pow_nonneg (zero_le_one.trans hz.one_lt_w.le) _)

theorem subset_product (hT : ∀ i ∈ T, i.Prime) (hs : S ⊆ T) :
    (∏ i ∈ S, i) ≤ ∏ i ∈ T, i :=
  Nat.le_of_dvd (prod_pos fun i hi => (hT i hi).pos) (prod_dvd_prod_of_subset S T id hs)

theorem factors_product (hp : ∀ i ∈ S, i.Prime) : (∏ i ∈ S, i).primeFactors = S := by
  have hn : 0 < ∏ i ∈ S, i := prod_pos fun i hi => (hp i hi).pos
  ext i
  rw [Nat.mem_primeFactors]
  refine ⟨?_,fun hi => ⟨hp i hi, dvd_prod_of_mem id hi, hn.ne'⟩⟩
  rintro ⟨hi,hd,_⟩
  obtain ⟨j,hj,hij⟩ := (hi.prime.dvd_finsetProd_iff id).mp hd
  exact ((Nat.prime_dvd_prime_iff_eq hi (hp j hj)).mp hij).symm ▸ hj

/-- The full-box pin count needs the product of a descent rather than
the bound obtained by multiplying the individual coordinate limits. -/
theorem mem_allPins (hz : LargeAt K z) (hv : Included f z N v)
    (hres : residual z v ≤ (K : ℝ) + 1)
    (hs : S ∈ NullModel.pins (family f z m v)) : S ∈ allPins z K := by
  obtain ⟨T,ht,hst⟩ := NullModel.mem_pins.mp hs
  obtain ⟨ps,u,hu,_,rfl⟩ := mem_family.mp ht
  have hT (i : ℕ) (hi : i ∈ ps.toFinset) := hv.available_prime (hu.available i (List.mem_toFinset.mp hi))
  have hS := fun i hi => hT i (hst hi)
  have hpos : 0 < ∏ i ∈ S, i := prod_pos fun i hi => (hS i hi).pos
  refine mem_image.mpr ⟨_,mem_Icc.mpr ⟨hpos, Nat.le_floor ?_⟩, factors_product hS⟩
  refine (Nat.cast_le.mpr (subset_product hT hst)).trans ?_
  change ((ps.toFinset.prod id : ℕ) : ℝ) ≤ _
  rw [List.prod_toFinset id hu.decreasing.nodup, List.map_id]
  have hsafe := hv.safe hz
  have hv₀ := (Nat.cast_pos (α := ℝ)).mpr hsafe.prod_pos
  have hs' := hu.safe hz hsafe
  have hp : (0 : ℝ) < ps.prod := by
    have h := hs'.prod_pos
    rw [hu.prod_path] at h
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun he => by simp [he] at h))
  have hf := hs'.floor
  have hN := Nat.cast_pos (α := ℝ) |>.mpr hz.ref_pos
  rw [SieveTree.residual, hu.prod_path, Nat.cast_mul, ← div_div, Real.log_div
    (div_pos hN hv₀).ne' hp.ne', sub_div] at hf
  have hw := zero_lt_one.trans hz.one_lt_w
  apply (Real.log_le_log_iff hp (pow_pos hw _)).mp
  rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat]
  apply (div_le_iff₀ (Real.log_pos hz.one_lt_w)).mp
  unfold SieveTree.residual at hres
  linarith

end PrimeCover.LargeModulus
