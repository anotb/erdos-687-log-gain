/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusHarmonic
public import PrimeCover.SmallModulusTransfer

@[expose] public section

/-! # Transfer for a fixed small-modulus test -/
noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus
open Sampling NullModel SieveTree SieveTree.Frozen
open scoped Classical

def pinnedAt (f : ℕ → ℕ) (z ε : ℝ) (v x : Node) (N m : ℕ) (S : Finset ℕ) : Prop :=
  S ∈ pins (family f z m x) ∧ 1 / 2 ≤ alarm x.available (family f z m x) S
    (mask (coord f v.path.prod) z N) N (w z) ε (V₀ z) (coord f v.path.prod)

namespace Bin
variable (d : Bin) {A : ℤ} {p i N m : ℕ} {z ε : ℝ} {x : Node}

theorem aligned_mem_selected (hp : p ∈ d.P) (hs : Squarefree d.q)
    (hb : d.b₀ = rep d.f d.q) (hq : p.Coprime d.q)
    (ha : (d.D : ℤ) * d.b₀ - A = d.qₐ * d.C)
    (hc : d.D.Coprime p) (he : Int.ModEq p ((d.D : ℤ) * d.f p) A)
    (hel : d.Eligible (small z ∪ x.available))
    (hF : ∀ T ∈ family d.f z m x, T ⊆ x.available)
    {v : Node} (hv : v.path.prod = p * d.q) {S : Finset ℕ} (hmark : pinnedAt d.f z ε v x N m S) :
    p ∈ d.selected (small z) x.available (family d.f z m x) S N (w z) ε (V₀ z) := by
  obtain ⟨hS,h⟩ := hmark
  rw [hv] at h
  have hsub := pin_subset hF hS
  let y := coord d.f (p * d.q)
  have hy : ∀ i ∈ small z ∪ x.available, d.input p i = y i := by
    intro i hi
    obtain ⟨hi,hR,hc'⟩ := hel i hi
    exact d.input_eq_coord hp hs hb hq ha hc he hi hR hc'
  have hmask : mask y z N = positions (small z) N y := by
    ext j
    rw [mask, positions, mem_filter, mem_filter]
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
    have hip := small_prime i hi
    have hci := (hel i (mem_union_left _ hi)).2.2
    have hpi := (Nat.coprime_primes hip (d.hP p hp).1).mpr fun eq =>
      (ne_of_lt ((hel i (mem_union_left _ hi)).2.1.trans_lt (d.hP p hp).2.1))
        (congrArg Nat.cast eq)
    have hsf := (Nat.squarefree_mul hq).mpr ⟨(d.hP p hp).1.squarefree,hs⟩
    have hlt : y i < i := (coord_spec d.f hsf (hpi.mul_right hci.symm) hip.pos).1
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, ne_comm]
  refine mem_filter.mpr ⟨hp,?_⟩
  change 1/2 ≤ alarm _ _ S (mask y z N) _ _ _ _ y at h
  rw [hmask] at h
  refine h.trans_eq ?_
  unfold alarm eventMass
  refine sum_congr rfl fun I hi => ?_
  have ht := test_local (small z) (family d.f z m x) S I N (w z) ε (V₀ z) (d.input p) y
    (fun i h => hy i (union_subset_union (Subset.refl _)
      (union_subset hsub (mem_powerset.mp hi)) h))
  rw [ht]
  rfl

end Bin

def pinMarks (P : Finset ℕ) (q D : ℕ) (A : ℤ) (f : ℕ → ℕ) (x : Node)
    (N m : ℕ) (z ε : ℝ) (S : Finset ℕ) : Finset ℕ :=
  P.filter fun p => D.Coprime p ∧ aligns f A D p ∧
    ∃ v : Node, v.path.prod = p * q ∧ pinnedAt f z ε v x N m S

theorem pinMarks_sub (P : Finset ℕ) (q D : ℕ) (A : ℤ) (f : ℕ → ℕ) (x : Node)
    (N m : ℕ) (z ε : ℝ) (S : Finset ℕ) :
    pinMarks P q D A f x N m z ε S ⊆ alignedMarks P q D A f x N m z ε := by
  intro p h
  obtain ⟨hp,hc,ha,v,hv,hS,hm⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hp,hc,ha,v,hv,S,mem_pins.mp hS,hm⟩

def Bin.SmallInput (d : Bin) (C ζ A ε z : ℝ) (K M : ℕ) : Prop :=
  ∀ (x : Node) (N m : ℕ) (S : Finset ℕ), d.Eligible (small z ∪ x.available) →
    |(d.C : ℝ)| ≤ d.R * d.H * scale z ^ 12 →
    Ready z K N m x.available (family d.f z m x) → m ≤ K + 1 → S ∈ pins (family d.f z m x) →
    (d.H : ℝ) ≤ d.R ^ (4 / 5 : ℝ) → w z ^ C < max (d.H : ℝ) (|(d.C : ℝ)| / d.R) →
    Int.gcd d.C d.H = 1 → 0 < d.H →
    SmallModulus.Input d x.available (family d.f z m x) S N K M z ε ζ A

theorem small_point (K M : ℕ) {A₀ C ζ ε β z ξ R : ℝ}
    (hgeom : 1 < w z ∧ 2 ≤ scale z ∧ w z ^ (K + 1) ≤ R)
    (hinput : ∀ d : Bin, d.R = R → d.ξ = ξ → d.SmallInput C ζ A₀ ε z K M)
    (ht : ∀ (d : Bin) {E S : Finset ℕ} {N m : ℕ} {F : Finset (Finset ℕ)},
      Ready z K N m E F → m ≤ K + 1 → S ⊆ E → SmallModulus.Input d E F S N K M z ε ζ A₀ →
      ((d.selected (small z) E F S N (w z) ε (V₀ z)).card : ℝ) / d.n ≤
        if S = ∅ then β else 1 / w z ^ M)
    {P : Finset ℕ} {q D : ℕ} {A : ℤ} {f : ℕ → ℕ} {x : Node} {N m : ℕ} {S : Finset ℕ}
    (hR : 1 < R) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hn : ξ * R / (16 * Real.log R) ≤ (P.card : ℝ))
    (hP : ∀ p ∈ P, p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ R + ξ * R ∧ p.Coprime q)
    (hq : Squarefree q) (hi : ∀ i ∈ small z ∪ x.available, q.Coprime i)
    (hD : 0 < D) (hr : Int.gcd A D = 1) (hA : |(A : ℝ)| ≤ q * R * scale z ^ 11)
    (hmin : ((D * exceptionalFactor f A D q : ℕ) : ℝ) ≤ R ^ (4/5 : ℝ))
    (hbig : w z ^ C < height R q f A D)
    (hready : Ready z K N m x.available (family f z m x)) (hm : m ≤ K+1)
    (hs : S ∈ pins (family f z m x)) :
    ((pinMarks P q D A f x N m z ε S).card : ℝ) / P.card ≤
      if S = ∅ then β else 1 / w z ^ M := by
  let H := D * exceptionalFactor f A D q
  let C₀ := numerator f A D q
  have hH : 0 < H := Nat.mul_pos hD (Nat.pos_of_ne_zero fun h0 =>
    hq.ne_zero ((factors_mul f A D hq).symm.trans (by rw [h0,mul_zero])))
  have hR₀ := zero_lt_one.trans hR
  let J := ⌈2 * |(C₀ : ℝ)| / (H * R)⌉₊ + 1
  have hsize : 2 * |(C₀ : ℝ)| ≤ H * R * J := by
    rw [mul_comm _ (J : ℝ), ← div_le_iff₀ (by positivity : 0 < (H : ℝ) * R)]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hd : D * q = alignedFactor f A D q * H := by
    unfold H
    rw [mul_left_comm, factors_mul f A D hq]
  let P' := P.filter fun p => D.Coprime p
  have hcoords (p : ℕ) (hp : p ∈ P') :
      ∃ (k : ℕ) (m : ℤ), k < p ∧ (p : ℤ) * m = C₀ + (H : ℤ) * k := by
    obtain ⟨hp,hd'⟩ := mem_filter.mp hp
    obtain ⟨hpr,_,_,hcop⟩ := hP p hp
    refine coordinates hpr (hpr.coprime_iff_not_dvd.mp ?_) C₀
    exact (hd'.symm.mul_right hcop).of_dvd_right (hd.symm ▸ dvd_mul_left _ _)
  choose! k u hu using hcoords
  let d : Bin := {
    P := P', R := R, ξ := ξ, n := P.card, H := H, C := C₀, q := q,
    qₐ := alignedFactor f A D q, b₀ := rep f q, D := D, f := f, k := k, m := u, K := J,
    hR := hR, hξ := hξ, hξ' := hξ', hn := hn, hP := fun p hp =>
      let h := hP p (mem_filter.mp hp).1
      ⟨h.1,h.2.1,h.2.2.1⟩
    hk := hu, hK := Nat.succ_pos _, hsize := hsize, hd := hd, hD := dvd_mul_right _ _,
    hq := alignedFactor_dvd _ _ _ _ }
  have hel : d.Eligible (small z ∪ x.available) := by
    intro i hi'
    have h : i.Prime ∧ (i : ℝ) ≤ w z ^ (K + 1) := by
      rcases mem_union.mp hi' with h | h
      · exact ⟨small_prime i h,(small_le hgeom.1.le i h).trans
          (le_self_pow₀ hgeom.1.le (Nat.succ_ne_zero K))⟩
      · exact ⟨(hready.band i h).1,(hready.band i h).2.2⟩
    exact ⟨h.1,h.2.trans hgeom.2.2,hi i hi'⟩
  have hhi := hinput d rfl rfl x N m S hel (numerator_bound f hq hD hR.le hgeom.2.1 hA)
    hready hm hs hmin hbig (numerator_coprime f hq hr) hH
  have hsub : pinMarks P q D A f x N m z ε S ⊆
      d.selected (small z) x.available (family f z m x) S N (w z) ε (V₀ z) := by
    intro p hp
    obtain ⟨hp,hc,he,v,hv,hv'⟩ := mem_filter.mp hp
    exact d.aligned_mem_selected (mem_filter.mpr ⟨hp,hc⟩) hq rfl (hP p hp).2.2.2
      (numerator_spec f A D q) hc he hel hready.subset hv hv'
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) d.n_pos.le).trans
    (ht d hready hm (pin_subset hready.subset hs) hhi)

end PrimeCover.LargeModulus
