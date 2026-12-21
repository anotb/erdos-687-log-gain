/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusFrozen

@[expose] public section

/-! # The aligned and exceptional factors of a squarefree modulus

The exceptional part is defined by literal nonalignment at its primes.
We identify the complementary factor with a gcd and prove the coprimality
and size assertions for the signed coordinate C, including C = 0.
-/
noncomputable section
open Finset
namespace PrimeCover.LargeModulus
open SieveTree SieveTree.Frozen
open scoped Classical

def aligns (f : ℕ → ℕ) (A : ℤ) (D p : ℕ) := Int.ModEq p ((D : ℤ) * f p) A

def exceptionalFactor (f : ℕ → ℕ) (A : ℤ) (D q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors with ¬ aligns f A D p, p

def alignedFactor (f : ℕ → ℕ) (A : ℤ) (D q : ℕ) : ℕ :=
  Int.gcd ((D : ℤ) * rep f q - A) q

def numerator (f : ℕ → ℕ) (A : ℤ) (D q : ℕ) : ℤ :=
  ((D : ℤ) * rep f q - A) / alignedFactor f A D q

variable {f : ℕ → ℕ} {A : ℤ} {D q p : ℕ}

theorem aligns.coprime (h : aligns f A D p) (hp : p.Prime) (hr : Int.gcd A D = 1) :
    D.Coprime p := by
  apply Nat.Coprime.symm
  refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
  have hd' : (p : ℤ) ∣ (D : ℤ) := by exact_mod_cast hd
  have ha : (p : ℤ) ∣ A := by
    have hh := dvd_add (Int.modEq_iff_dvd.mp h) (dvd_mul_of_dvd_left hd' (f p : ℤ))
    simpa only [sub_add_cancel] using hh
  exact hp.not_dvd_one (hr ▸ Int.dvd_gcd ha hd')

theorem alignedFactor_dvd (f : ℕ → ℕ) (A : ℤ) (D q : ℕ) : alignedFactor f A D q ∣ q := by
  unfold alignedFactor
  exact_mod_cast Int.gcd_dvd_right ((D : ℤ) * rep f q - A) (q : ℤ)

theorem dvd_alignedFactor (hq : Squarefree q) (hp : p ∈ q.primeFactors) :
    p ∣ alignedFactor f A D q ↔ aligns f A D p := by
  have hd : (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  have he := (Int.natCast_modEq_iff.mpr ((rep_spec f hq).hits p hp)).mul_left (D : ℤ)
  rw [alignedFactor, Int.dvd_gcd_iff, and_iff_left hd, ← Int.modEq_iff_dvd]
  exact ⟨fun h => (h.trans he).symm, fun h => (he.trans h).symm⟩

theorem factors_mul (f : ℕ → ℕ) (A : ℤ) (D : ℕ) (hq : Squarefree q) :
    alignedFactor f A D q * exceptionalFactor f A D q = q := by
  have hd := alignedFactor_dvd f A D q
  have hsf := hq.squarefree_of_dvd hd
  have h : (alignedFactor f A D q).primeFactors =
      q.primeFactors.filter (aligns f A D) := by
    ext p
    rw [mem_filter]
    constructor
    · intro hp
      have h' := Nat.mem_primeFactors.mp hp
      have hi := Nat.mem_primeFactors.mpr ⟨h'.1,h'.2.1.trans hd,hq.ne_zero⟩
      exact ⟨hi, (dvd_alignedFactor hq hi).mp h'.2.1⟩
    · rintro ⟨hp,ha⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (dvd_alignedFactor hq hp).mpr ha,hsf.ne_zero⟩
  have he := prod_filter_mul_prod_filter_not q.primeFactors (aligns f A D) id
  rw [← h] at he
  simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hsf,
    Nat.prod_primeFactors_of_squarefree hq, exceptionalFactor] using he

theorem numerator_spec (f : ℕ → ℕ) (A : ℤ) (D q : ℕ) :
    (D : ℤ) * rep f q - A = alignedFactor f A D q * numerator f A D q := by
  rw [numerator, mul_comm ((alignedFactor f A D q) : ℤ)]
  exact (Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)).symm

theorem numerator_coprime (f : ℕ → ℕ) (hq : Squarefree q) (hr : Int.gcd A D = 1) :
    Int.gcd (numerator f A D q) ((D * exceptionalFactor f A D q : ℕ) : ℤ) = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one, Nat.cast_mul]
  apply IsCoprime.mul_right
  · have hc : IsCoprime ((D : ℤ) * rep f q - A) D := by
      rw [sub_eq_neg_add, mul_comm]
      exact (Int.isCoprime_iff_gcd_eq_one.mpr hr).neg_left.add_mul_right_left _
    exact hc.of_isCoprime_of_dvd_left
      ⟨alignedFactor f A D q, (numerator_spec f A D q).trans (mul_comm _ _)⟩
  · have hg : 0 < alignedFactor f A D q :=
      Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hq.ne_zero)
    have he : exceptionalFactor f A D q = q / alignedFactor f A D q := by
      exact (Nat.eq_div_of_mul_eq_right hg.ne' (factors_mul f A D hq))
    rw [he, Int.natCast_div, Int.isCoprime_iff_gcd_eq_one]
    exact Int.gcd_div_gcd_div_gcd hg

/-- The numerator hypothesis follows from |A| ≤ QR Z¹⁰ and Q ≤ q Z. -/
theorem numerator_bound {R Z : ℝ} (f : ℕ → ℕ) (hq : Squarefree q)
    (hD : 0 < D) (hR : 1 ≤ R) (hZ : 2 ≤ Z)
    (ha : |(A : ℝ)| ≤ q * R * Z ^ 11) :
    |(numerator f A D q : ℝ)| ≤ R * (D * exceptionalFactor f A D q : ℕ) * Z ^ 12 := by
  have hpos : (0 : ℝ) < alignedFactor f A D q := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (hq.squarefree_of_dvd (alignedFactor_dvd f A D q)).ne_zero)
  have h₀ : 0 ≤ Z := by linarith
  have h₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hrep : (rep f q : ℝ) ≤ q := Nat.cast_le.mpr (rep_spec f hq).upper
  have hid : (D : ℝ) * rep f q - A =
      alignedFactor f A D q * (numerator f A D q : ℝ) := by
    exact_mod_cast numerator_spec f A D q
  have hfac : (alignedFactor f A D q : ℝ) * exceptionalFactor f A D q = q := by
    exact_mod_cast factors_mul f A D hq
  apply le_of_mul_le_mul_left _ hpos
  rw [← abs_of_pos hpos, ← abs_mul, ← hid, abs_of_pos hpos, Nat.cast_mul]
  have hmul : (1 : ℝ) ≤ Z ^ 11 := one_le_pow₀ (by linarith)
  calc
    _ ≤ (D : ℝ) * q + q * R * Z ^ 11 := by
      refine (abs_sub _ _).trans (add_le_add ?_ ha)
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hrep (Nat.cast_nonneg _)
    _ ≤ (D : ℝ) * q * R * Z ^ 11 + D * q * R * Z ^ 11 := by
      refine add_le_add ?_ ?_
      · nlinarith only [mul_le_mul_of_nonneg_left
          (one_le_mul_of_one_le_of_one_le hR hmul) (show 0 ≤ (D : ℝ) * q by positivity)]
      · have hR₀ : 0 ≤ R := zero_le_one.trans hR
        nlinarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (q : ℝ) * R * Z ^ 11 by positivity)]
    _ ≤ (D : ℝ) * q * R * Z ^ 12 := by
      have hR₀ : 0 ≤ R := zero_le_one.trans hR
      nlinarith only [mul_le_mul_of_nonneg_right hZ
        (show 0 ≤ (D : ℝ) * q * R * Z ^ 11 by positivity)]
    _ = _ := by
      linear_combination - (D : ℝ) * R * Z ^ 12 * hfac

end PrimeCover.LargeModulus
