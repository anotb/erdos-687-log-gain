/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Sandwich
public import PrimeCover.InteriorSupport
public import PrimeCover.NullModelCounts
public import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section

/-! # Coordinates and the two rounded frozen endpoints

The deterministic comparison here works for every assignment of residues.
Each included node gives a positive representative in [1,d] and an affine
change of variables preserving all small-prime and descendant tests.
-/

noncomputable section
namespace PrimeCover.SieveTree.Frozen
open Finset

variable {f e : ℕ → ℕ} {K m N p d b J : ℕ} {z ε ξ : ℝ} {u v t : Node}

/-- A simultaneous residue represented positively, also for d = 1. -/
structure Represents (f : ℕ → ℕ) (d b : ℕ) : Prop where
  pos : 0 < b
  upper : b ≤ d
  hits : ∀ p ∈ d.primeFactors, b ≡ f p [MOD p]

theorem exists_rep (f : ℕ → ℕ) (hd : Squarefree d) : ∃ b, Represents f d b := by
  have ha : ∀ p ∈ d.primeFactors, p ≠ 0 :=
    fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hc : Set.Pairwise (d.primeFactors : Set ℕ)
      (fun i j => Nat.Coprime i j) := fun _ hi _ hj hne =>
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr hne
  let x := Nat.chineseRemainderOfFinset f id d.primeFactors ha hc
  have hx : x.val < d := by
    simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hd] using
      Nat.chineseRemainderOfFinset_lt_prod f id ha hc
  rcases Nat.eq_zero_or_pos x.val with hn | hn
  · refine ⟨d, Nat.pos_of_ne_zero hd.ne_zero, le_rfl, fun p hp => ?_⟩
    have h : d ≡ x.val [MOD p] := by
      rw [hn]
      exact Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    exact h.trans (x.property p hp)
  · exact ⟨x.val, hn, hx.le, x.property⟩

theorem Represents.iff_modEq (hb : Represents f d b) (hd : Squarefree d) (n : ℕ) :
    (∀ p ∈ d.primeFactors, n ≡ f p [MOD p]) ↔ n ≡ b [MOD d] := by
  constructor
  · intro h
    have ht := Sampling.NullModel.modEq_prod
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun p hp => (h p hp).trans (hb.hits p hp).symm)
    rwa [Nat.prod_primeFactors_of_squarefree hd] at ht
  · exact fun h p hp => (h.of_dvd (Nat.dvd_of_mem_primeFactors hp)).trans (hb.hits p hp)

theorem Represents.exists_index (hb : Represents f d b) {n : ℕ} (hn : 0 < n)
    (h : n ≡ b [MOD d]) : ∃ j, b + d * j = n := by
  have hle : b ≤ n := by
    by_contra! hlt
    have hdiv := (Nat.modEq_iff_dvd' hlt.le).mp h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv
    have := hb.upper
    omega
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).mp h.symm
  exact ⟨j, by omega⟩

/-- Index of a prescribed residue under the change n = b + d * j. -/
theorem exists_class (a : ℕ) (hcop : p.Coprime d) (hp : 0 < p) (hb : b ≤ d) :
    ∃ k < p, ∀ j, b + d * j ≡ a [MOD p] ↔ j ≡ k [MOD p] := by
  let x := Nat.chineseRemainder hcop a b
  have hxd : x.val + d * p ≡ b [MOD d] := by
    simpa only [add_zero] using x.property.2.add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d p))
  have hxp : x.val + d * p ≡ a [MOD p] := by
    simpa only [add_zero] using x.property.1.add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p d))
  have hle := hb.trans ((Nat.le_mul_of_pos_right d hp).trans (Nat.le_add_left _ x.val))
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hxd.symm
  have hka : b + d * k ≡ a [MOD p] := by rw [show b + d * k = x.val + d * p by omega]; exact hxp
  have hred : k ≡ k % p [MOD p] := (Nat.mod_mod k p).symm
  refine ⟨k % p, Nat.mod_lt k hp, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (Nat.ModEq.cancel_left_of_coprime hcop
      (Nat.ModEq.add_left_cancel' b (h.trans hka.symm))).trans hred
  · exact (((h.trans hred.symm).mul_left d).add_left b).trans hka

/-- Canonical positive lift, used also for the other-product coordinate q. -/
def rep (f : ℕ → ℕ) (d : ℕ) : ℕ :=
  if h : Squarefree d then (exists_rep f h).choose else 0

theorem rep_spec (f : ℕ → ℕ) (hd : Squarefree d) : Represents f d (rep f d) := by
  rw [rep, dite_eq_left hd]
  exact (exists_rep f hd).choose_spec

theorem Represents.unique (hb : Represents f d b) (hd : Squarefree d) : b = rep f d := by
  have hr := rep_spec f hd
  have h := (hb.iff_modEq hd _).mp hr.hits
  obtain ⟨j, hj⟩ := hb.exists_index hr.pos h
  obtain ⟨i, hi⟩ := hr.exists_index hb.pos h.symm
  omega

/-- Canonical change of every class coprime to the progression modulus. -/
def coord (f : ℕ → ℕ) (d p : ℕ) : ℕ :=
  if h : Squarefree d ∧ p.Coprime d ∧ 0 < p then
    (exists_class (f p) h.2.1 h.2.2 (rep_spec f h.1).upper).choose
  else 0

theorem coord_spec (f : ℕ → ℕ) (hd : Squarefree d) (hc : p.Coprime d) (hp : 0 < p) :
    coord f d p < p ∧ ∀ j, rep f d + d * j ≡ f p [MOD p] ↔ j ≡ coord f d p [MOD p] := by
  unfold coord
  rw [dite_eq_left (show Squarefree d ∧ p.Coprime d ∧ 0 < p from ⟨hd, hc, hp⟩)]
  exact (exists_class (f p) hc hp (rep_spec f hd).upper).choose_spec

/-- Distinguishing any one prime in a box. The other product d can be 1. -/
theorem rep_mul (f : ℕ → ℕ) (hd : Squarefree d) (hc : p.Coprime d) (hp : p.Prime) :
    rep f (p * d) = rep f d + d * coord f d p := by
  have h := rep_spec f hd
  obtain ⟨hlt, hh⟩ := coord_spec f hd hc hp.pos
  have hpos := h.pos
  have hle := h.upper
  symm
  apply Represents.unique _ ((Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hd⟩)
  refine ⟨by omega, ?_, ?_⟩
  · calc
      _ ≤ d + d * coord f d p := by omega
      _ = (coord f d p + 1) * d := by ring
      _ ≤ p * d := Nat.mul_le_mul_right d hlt
  · intro q hq
    rw [Nat.primeFactors_mul hp.ne_zero hd.ne_zero, hp.primeFactors, mem_union,
      mem_singleton] at hq
    rcases hq with rfl | hq
    · exact (hh _).mpr (Nat.ModEq.refl _)
    · have hm : rep f d + d * coord f d p ≡ rep f d [MOD d] := by
        simpa only [add_zero] using
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d (coord f d p))).add_left (rep f d)
      exact (hm.of_dvd (Nat.dvd_of_mem_primeFactors hq)).trans (h.hits q hq)

/-- Exact length of the nonnegative progression index interval. -/
def span (N d b : ℕ) : ℕ := (N + d - b) / d

theorem lt_span_iff (hd : 0 < d) (hb : b ≤ d) {j : ℕ} :
    j < span N d b ↔ b + d * j ≤ N := by
  rw [Nat.lt_iff_add_one_le, span, Nat.le_div_iff_mul_le hd, Nat.add_mul, one_mul,
    mul_comm j d]
  omega

theorem span_bounds (hd : 0 < d) (hb : 0 < b) (hb' : b ≤ d) (N : ℕ) :
    ⌊(N : ℝ) / d⌋₊ ≤ span N d b ∧ span N d b ≤ ⌈(N : ℝ) / d⌉₊ := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · have h : ⌊(N : ℝ) / d⌋₊ * d ≤ N := by
      exact_mod_cast (le_div_iff₀ hd').mp (Nat.floor_le (show 0 ≤ (N : ℝ) / d by positivity))
    exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
  · have h : N ≤ ⌈(N : ℝ) / d⌉₊ * d := by
      exact_mod_cast (div_le_iff₀ hd').mp (Nat.le_ceil ((N : ℝ) / d))
    by_contra! hlt
    have hle := (lt_span_iff hd hb').mp hlt
    rw [mul_comm d] at hle
    omega

/-- Coordinates surviving all small primes. -/
def mask (e : ℕ → ℕ) (z : ℝ) (J : ℕ) : Finset ℕ :=
  (range J).filter fun j => ∀ p ∈ primesUpTo ⌊w z⌋₊, ¬ j ≡ e p [MOD p]

theorem mask_mono (e : ℕ → ℕ) (z : ℝ) {I J : ℕ} (h : I ≤ J) :
    mask e z I ⊆ mask e z J :=
  filter_subset_filter _ (range_mono h)

theorem available_coprime (hi : Included f z N v) (hp : p ∈ v.available) :
    p.Coprime v.path.prod :=
  (hi.available_prime hp).coprime_iff_not_dvd.mpr (fun hd =>
    hi.unused hp (Nat.mem_primeFactors.mpr ⟨hi.available_prime hp, hd, hi.squarefree.ne_zero⟩))

theorem small_coprime (hi : Included f z N v) (hz : LargeAt K z)
    (hp : p ∈ primesUpTo ⌊w z⌋₊) : p.Coprime v.path.prod := by
  obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
  have hle : (p : ℝ) ≤ w z := (Nat.cast_le.mpr (mem_Icc.mp hmem).2).trans
    (Nat.floor_le (zero_le_one.trans hz.one_lt_w.le))
  exact hpr.coprime_iff_not_dvd.mpr (fun hd => hle.not_gt
    (hi.large_factors hz p (Nat.mem_primeFactors.mpr ⟨hpr, hd, hi.squarefree.ne_zero⟩)))

/-- Exact affine parametrization of every point at the entry. -/
theorem points_image (hi : Included f z N v) (hz : LargeAt K z) :
    v.points =
      (mask (coord f v.path.prod) z (span N v.path.prod (rep f v.path.prod))).image
        (fun j => rep f v.path.prod + v.path.prod * j) := by
  have hb := rep_spec f hi.squarefree
  have hd := (hi.safe hz).prod_pos
  have he (j : ℕ) :
      (∀ p ∈ primesUpTo ⌊w z⌋₊, ¬ rep f v.path.prod + v.path.prod * j ≡ f p [MOD p]) ↔
      (∀ p ∈ primesUpTo ⌊w z⌋₊, ¬ j ≡ coord f v.path.prod p [MOD p]) :=
    forall_congr' fun p => forall_congr' fun hp =>
      not_congr ((coord_spec f hi.squarefree (small_coprime hi hz hp)
        (mem_filter.mp hp).2.pos).2 j)
  rw [hi.points_eq]
  ext n
  simp only [modulusPoints, survivors, mask, mem_filter, mem_Icc, mem_image, mem_range,
    hb.iff_modEq hi.squarefree, lt_span_iff hd hb.upper]
  constructor
  · rintro ⟨⟨⟨hn, hn'⟩, hsmall⟩, hm⟩
    obtain ⟨j, hj⟩ := hb.exists_index hn hm
    exact ⟨j, ⟨hj.symm ▸ hn', (he j).mp (hj.symm ▸ hsmall)⟩, hj⟩
  · rintro ⟨j, ⟨hle, hsmall⟩, rfl⟩
    refine ⟨⟨⟨hb.pos.trans_le (Nat.le_add_right _ _), hle⟩, (he j).mpr hsmall⟩, ?_⟩
    simpa only [add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right v.path.prod j)).add_left (rep f v.path.prod)

/-- The actual count at once for every depth, including the empty path. -/
theorem hits_eq (hi : Included f z N v) (hz : LargeAt K z) (m : ℕ) :
    hits (coord f v.path.prod)
      (mask (coord f v.path.prod) z (span N v.path.prod (rep f v.path.prod)))
      (family f z m v) = depthTotal f (admission z) raw m v := by
  rw [← family_count]
  refine sum_congr rfl ?_
  intro T hT
  obtain ⟨ps, u, hd, _, rfl⟩ := mem_family.mp hT
  have hinj : Function.Injective (fun j => rep f v.path.prod + v.path.prod * j) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left (hi.safe hz).prod_pos (Nat.add_left_cancel h)
  rw [points_image hi hz, filter_image, card_image_of_injective _ hinj]
  congr 2
  ext j
  simp only [mem_filter]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => ?_
  have hmem := hd.available p (List.mem_toFinset.mp hp)
  exact ((coord_spec f hi.squarefree (available_coprime hi hmem)
    (hi.available_prime hmem).pos).2 j).symm

end PrimeCover.SieveTree.Frozen
