/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Statement

@[expose] public section

/-! # Deleting the remaining prime divisors

The interval counted by `survivors` starts at 1. For a signed starting point
`a`, the offset of its corresponding integer is therefore `m - 1`.
-/

namespace PrimeCover

/-- The quotient map is injective on a single residue class. -/
private theorem card_row_le (N p c : ℕ) :
    ((Finset.Icc 1 N).filter fun m => m ≡ c [MOD p]).card ≤ N / p + 1 := by
  let R := Finset.range (N / p + 1)
  suffices ((Finset.Icc 1 N).filter fun m => m ≡ c [MOD p]).card ≤ R.card by
    simpa [R] using this
  apply Finset.card_le_card_of_injOn (fun m => m / p)
  · intro m hm
    have hmN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmN))
  · intro m hm n hn hmn
    have hm' : m ≡ c [MOD p] := (Finset.mem_filter.mp hm).2
    have hn' : n ≡ c [MOD p] := (Finset.mem_filter.mp hn).2
    exact Nat.ext_div_modEq hmn (hm'.trans hn'.symm)

private def shiftedClass (a : ℤ) (p : ℕ) : ℕ :=
  ((1 - a) % (p : ℤ)).toNat

private theorem shiftedClass_hit (a : ℤ) {p m : ℕ} (hp : p ≠ 0) (hm : 1 ≤ m)
    (hd : p ∣ (a + ((m - 1 : ℕ) : ℤ)).natAbs) : m ≡ shiftedClass a p [MOD p] := by
  have hd' : (p : ℤ) ∣ a + ((m - 1 : ℕ) : ℤ) :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
  apply Int.natCast_modEq_iff.mp
  unfold shiftedClass
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hp))]
  refine Int.ModEq.symm ((Int.mod_modEq (1 - a) p).trans ?_)
  rw [Int.modEq_iff_dvd, show (m : ℤ) - (1 - a) = a + ((m - 1 : ℕ) : ℤ) by omega]
  exact hd'

/-- Each of at most `k` remaining prime divisors exceeds `x`.
It can remove at most `N / (x + 1) + 1` integers, even when `x > N`. -/
theorem jacobsthal_of_count_nat (k N x : ℕ)
    (h : ∀ f : ℕ → ℕ, k * (N / (x + 1) + 1) < (survivors x N f).card) :
    IsJacobsthalBound k N := by
  intro n hn hk a
  let f := shiftedClass a
  let P := n.primeFactors.filter (fun p => x < p)
  let row := fun p => (Finset.Icc 1 N).filter fun m => m ≡ f p [MOD p]
  have hP : P.card ≤ k := (Finset.card_filter_le _ _).trans hk
  have hrows : (P.biUnion row).card ≤ k * (N / (x + 1) + 1) := by
    refine (Finset.card_biUnion_le_card_mul P row (N / (x + 1) + 1) ?_).trans
      (Nat.mul_le_mul_right _ hP)
    intro p hp
    have hxp : x + 1 ≤ p := (Finset.mem_filter.mp hp).2
    exact (card_row_le N p (f p)).trans
      (Nat.add_le_add_right (Nat.div_le_div_left hxp (Nat.succ_pos x)) 1)
  obtain ⟨m, hm, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card (hrows.trans_lt (h f))
  obtain ⟨hmI, hsurv⟩ := Finset.mem_filter.mp hm
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmI
  refine ⟨m - 1, (Nat.sub_lt hm1 Nat.one_pos).trans_le hmN, ?_⟩
  by_contra hbad
  obtain ⟨p, hp, hd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hit : m ≡ f p [MOD p] := shiftedClass_hit a hp.ne_zero hm1 hd
  rcases le_or_gt p x with hpx | hxp
  · have hsmall : p ∈ primesUpTo x :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpx⟩, hp⟩
    exact hsurv p hsmall hit
  · have hlarge : p ∈ P :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩, hxp⟩
    exact hout (Finset.mem_biUnion.mpr ⟨p, hlarge, Finset.mem_filter.mpr ⟨hmI, hit⟩⟩)

/-- A sufficient survivor count at a positive real cutoff for the
Jacobsthal bound, uniformly in the starting point and modulus. -/
theorem jacobsthal_of_count (k N : ℕ) (z : ℝ) (hz : 0 < z)
    (h : ∀ f : ℕ → ℕ, (k : ℝ) * (1 + (N : ℝ) / z) <
      ((survivors ⌊z⌋₊ N f).card : ℝ)) : IsJacobsthalBound k N := by
  apply jacobsthal_of_count_nat k N ⌊z⌋₊
  intro f
  have hfloor : z < ((⌊z⌋₊ + 1 : ℕ) : ℝ) := by
    simpa using Nat.lt_floor_add_one z
  have hdiv : ((N / (⌊z⌋₊ + 1) : ℕ) : ℝ) ≤ (N : ℝ) / z :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hz hfloor.le)
  apply (Nat.cast_lt (α := ℝ)).mp
  refine lt_of_le_of_lt ?_ (h f)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hdiv 1) (Nat.cast_nonneg k)

end PrimeCover
