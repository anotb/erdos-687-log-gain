/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusRational
public import PrimeCover.NullModelPositions

@[expose] public section

/-! # The large-modulus case of the transfer lemma

The input here consists of the OpenAI point-counting sieve and pair
sieve. Upstream.LargeModulus supplies both. This statement uses the actual
marks of Frozen.markedAt, a reduced signed rational, the literal product
of unaligned factors, and the full population of the prime bin. It covers
the union of every allowed pin, with arbitrary fixed polynomial decay.
-/
noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus
open Sampling SieveTree SieveTree.Frozen
open scoped Classical

/-- No truncation on the list size or popularity of A/D is needed. -/
def Transfer (K M : ℕ) (α ξ ε : ℝ) : Prop :=
  ∀ᶠ z : ℝ in atTop, ∀ (P : Finset ℕ) (R Q : ℝ) (q D : ℕ) (A : ℤ)
    (f : ℕ → ℕ) (x : Node) (N m : ℕ),
    z ^ α ≤ R → ξ * R / (16 * Real.log R) ≤ (P.card : ℝ) →
    (∀ p ∈ P, p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ R + ξ * R ∧ p.Coprime q) →
    Squarefree q → (∀ i ∈ small z ∪ x.available, q.Coprime i) →
    0 < D → Int.gcd A D = 1 → Q ≤ q * scale z → |(A : ℝ)| ≤ Q * R * scale z ^ 10 →
    R ^ (4/5 : ℝ) ≤ ((D * exceptionalFactor f A D q : ℕ) : ℝ) →
    ((D * exceptionalFactor f A D q : ℕ) : ℝ) ≤ R * scale z ^ 10 →
    Ready z K N m x.available (family f z m x) → m ≤ K + 1 →
    ((alignedMarks P q D A f x N m z ε).card : ℝ) / P.card ≤ 1 / w z ^ M

/-- An aligned prime in a reduced rational is automatically coprime to D. -/
theorem mem_alignedMarks {P : Finset ℕ} {z ε : ℝ} {q D N m p : ℕ}
    {A : ℤ} {f : ℕ → ℕ} {x : Node} (hp : p.Prime) (hr : Int.gcd A D = 1) :
    p ∈ alignedMarks P q D A f x N m z ε ↔
      p ∈ P ∧ aligns f A D p ∧ ∃ v : Node, v.path.prod = p*q ∧ markedAt f z ε v x N m := by
  rw [alignedMarks, mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.2.1.coprime hp hr,h.2⟩⟩

theorem eventual_geometry (K : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ z : ℝ in atTop, 1 < w z ∧ 2 ≤ scale z ∧ w z ^ (K + 1) ≤ z ^ α := by
  filter_upwards [eventually_LargeAt K, tendsto_w_atTop.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    log_power (K + 1) hα] with z hz hw hll hp
  change 1 ≤ Real.log (Real.log z) at hll
  have hlog := (Real.log_pos hz.one_lt).le
  refine ⟨hz.one_lt_w, hw.trans ?_,
    (pow_le_pow_left₀ (zero_le_one.trans hz.one_lt_w.le)
      (show w z ≤ Real.log z from div_le_self hlog (one_le_pow₀ hll)) _).trans hp⟩
  have hll' := zero_lt_one.trans_le hll
  have hw' : w z ≤ Real.log z / Real.log (Real.log z) :=
    div_le_div_of_nonneg_left hlog hll' (by nlinarith)
  exact hw'.trans (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))

theorem transfer_of_pair_sieve (hs : Interior.InputSieve) (K M : ℕ) {α ξ ε : ℝ}
    (hα : 0 < α) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hε : 0 < ε)
    (hpair : ∃ L : ℝ, 0 < L ∧ ∀ᶠ z : ℝ in atTop, ∀ d : Bin, z ^ α ≤ d.R →
      2 ≤ d.H → Int.gcd d.C d.H = 1 → d.R ^ (4/5 : ℝ) ≤ d.H →
      (d.H : ℝ) ≤ d.R * scale z ^ 11 → d.Sieved L (scale z ^ 2)) :
    Transfer K M α ξ ε := by
  obtain ⟨L,hL,hpair⟩ := hpair
  filter_upwards [eventually_LargeAt K, eventual_geometry K hα, hpair,
    NullModel.eventual_positions hs K ((K+1)*(K+1)+M+2) hε,
    Bin.eventual_accepted K M hε hα hξ hL.le] with z hz hgeo hpair hsmall hmark
  intro P R Q q D A f x N m hlo hn hP hq hi hD hr hQ hA hmin hmax hready hm
  obtain ⟨hw,hZ,hwR⟩ := hgeo
  have hR := (Real.one_lt_rpow hz.one_lt hα).trans_le hlo
  have hR₀ := zero_lt_one.trans hR
  have hZ₀ : 1 ≤ scale z := by linarith
  have hZ' := zero_lt_one.trans_le hZ₀
  let H := D * exceptionalFactor f A D q
  let C := numerator f A D q
  have hH : 2 ≤ H := by
    have h : (1 : ℝ) < H := (Real.one_lt_rpow hR (by norm_num : (0 : ℝ) < 4/5)).trans_le hmin
    exact_mod_cast h
  have hC : |(C : ℝ)| ≤ R * H * scale z ^ 12 := by
    refine numerator_bound f hq hD hR.le hZ (hA.trans ?_)
    have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ hR₀.le)
      (pow_nonneg hZ'.le 10)
    exact ha.trans_eq (by ring)
  obtain ⟨J,hJ,hsize,hJ'⟩ := pieces_exist hR₀ hZ₀ hC
  have hd : D * q = alignedFactor f A D q * H := by
    unfold H
    rw [mul_left_comm, factors_mul f A D hq]
  let P' := P.filter fun p => D.Coprime p
  have hcoords (p : ℕ) (hp : p ∈ P') :
      ∃ (k : ℕ) (m : ℤ), k < p ∧ (p : ℤ) * m = C + (H : ℤ) * k := by
    obtain ⟨hp,hd'⟩ := mem_filter.mp hp
    obtain ⟨hpr,_,_,hcop⟩ := hP p hp
    refine coordinates hpr (hpr.coprime_iff_not_dvd.mp ?_) C
    exact (hd'.symm.mul_right hcop).of_dvd_right (hd.symm ▸ dvd_mul_left _ _)
  choose! k u hu using hcoords
  let d : Bin := {
    P := P', R := R, ξ := ξ, n := P.card, H := H, C := C, q := q,
    qₐ := alignedFactor f A D q, b₀ := rep f q, D := D, f := f, k := k, m := u, K := J,
    hR := hR, hξ := hξ, hξ' := hξ', hn := hn, hP := fun p hp =>
      let h := hP p (mem_filter.mp hp).1
      ⟨h.1,h.2.1,h.2.2.1⟩
    hk := hu, hK := hJ, hsize := hsize, hd := hd, hD := dvd_mul_right _ _,
    hq := alignedFactor_dvd _ _ _ _ }
  have hel : d.Eligible (small z ∪ x.available) := by
    intro i hi'
    have h : i.Prime ∧ (i : ℝ) ≤ w z ^ (K + 1) := by
      rcases mem_union.mp hi' with h | h
      · exact ⟨small_prime i h,(small_le hw.le i h).trans
          (le_self_pow₀ hw.le (Nat.succ_ne_zero K))⟩
      · exact ⟨(hready.band i h).1,(hready.band i h).2.2⟩
    exact ⟨h.1,h.2.trans (hwR.trans hlo),hi i hi'⟩
  have hsieve := hpair d hlo hH (numerator_coprime f hq hr) hmin
    (hmax.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hZ₀ (by decide : 10 ≤ 11)) hR₀.le))
  have hN : w z ≤ (N : ℝ) := (le_self_pow₀ hw.le (by decide : 10 ≠ 0)).trans hready.length_min
  have hex : exceptionalSmall (family f z m x) N z ε ≤ 1 / w z ^ ((K+1)*(K+1)+M+2) :=
    hsmall hN hready.band hready.subset
  have hit := hmark d hlo le_rfl hJ' hel hsieve hready hm hex
  have hsub : alignedMarks P q D A f x N m z ε ⊆ d.accepted x.available
      (family f z m x) N z ε := by
    intro p hp
    obtain ⟨hp,hc,he,v,hv,hv'⟩ := mem_filter.mp hp
    exact d.aligned_mem_accepted (mem_filter.mpr ⟨hp,hc⟩) hq rfl (hP p hp).2.2.2
      (numerator_spec f A D q) hc he hel hready.subset hv hv'
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) d.n_pos.le).trans hit

end PrimeCover.LargeModulus
