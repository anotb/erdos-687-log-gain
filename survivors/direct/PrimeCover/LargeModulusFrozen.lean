/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusAverage

@[expose] public section

/-! # Temporary alignment preserves the actual frozen test

At a prime p with D f(p) = A modulo p, the temporary class from C + H k
is the canonical coordinate in the progression for q. At every smaller
test prime, this gives the exact residue used by Frozen.markedAt.
-/
noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus
open Sampling NullModel SieveTree SieveTree.Frozen
open scoped Classical

def alignedMarks (P : Finset ℕ) (q D : ℕ) (A : ℤ) (f : ℕ → ℕ) (x : Node)
    (N m : ℕ) (z ε : ℝ) : Finset ℕ :=
  P.filter fun p => D.Coprime p ∧ Int.ModEq p ((D : ℤ) * f p) A ∧
    ∃ v : Node, v.path.prod = p * q ∧ markedAt f z ε v x N m

namespace Bin
variable (d : Bin) {A : ℤ} {p i N m : ℕ} {z ε : ℝ} {x : Node}

theorem k_eq_coord (hp : p ∈ d.P) (hs : Squarefree d.q)
    (hb : d.b₀ = rep d.f d.q) (hq : p.Coprime d.q)
    (ha : (d.D : ℤ) * d.b₀ - A = d.qₐ * d.C)
    (hc : d.D.Coprime p) (he : Int.ModEq p ((d.D : ℤ) * d.f p) A) :
    d.k p = coord d.f d.q p := by
  have hprime := (d.hP p hp).1
  obtain ⟨hlt, hm⟩ := d.hk p hp
  obtain ⟨hf,hj⟩ := coord_spec d.f hs hq hprime.pos
  refine Nat.ModEq.eq_of_lt_of_lt ((hj _).mp ?_) hlt hf
  rw [← hb, ← ZMod.natCast_eq_natCast_iff]
  apply (ZMod.unitOfCoprime d.D hc).mul_right_inj.mp
  have hD : (d.D : ℤ) * d.q = (d.qₐ : ℤ) * d.H := by exact_mod_cast d.hd
  have hid : (d.D : ℤ) * (d.b₀ + d.q * (d.k p : ℤ)) =
      A + d.qₐ * ((p : ℤ) * d.m p) := by
    rw [hm]
    linear_combination ha + (d.k p : ℤ) * hD
  have hmod := congrArg (fun v : ℤ => (v : ZMod p)) hid
  have he' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr he
  rw [ZMod.coe_unitOfCoprime]
  push_cast at he' hmod ⊢
  simpa [he'] using hmod

theorem input_eq_coord (hp : p ∈ d.P) (hs : Squarefree d.q)
    (hb : d.b₀ = rep d.f d.q) (hq : p.Coprime d.q)
    (ha : (d.D : ℤ) * d.b₀ - A = d.qₐ * d.C)
    (hc : d.D.Coprime p) (he : Int.ModEq p ((d.D : ℤ) * d.f p) A)
    (hi : i.Prime) (hle : (i : ℝ) ≤ d.R) (hi' : d.q.Coprime i) :
    d.input p i = coord d.f (p * d.q) i := by
  have hprime := (d.hP p hp).1
  have hpi : i.Coprime p := (Nat.coprime_primes hi hprime).mpr fun eq =>
    (ne_of_lt (hle.trans_lt (d.hP p hp).2.1)) (congrArg Nat.cast eq)
  have hsf := (Nat.squarefree_mul hq).mpr ⟨hprime.squarefree,hs⟩
  obtain ⟨hlt,hj⟩ := coord_spec d.f hsf (hpi.mul_right hi'.symm) hi.pos
  let j := coord d.f (p * d.q) i
  have h := (hj j).mpr (Nat.ModEq.refl _)
  rw [rep_mul d.f hs hq hprime, ← hb, ← d.k_eq_coord hp hs hb hq ha hc he,
    show d.b₀ + d.q * d.k p + p * d.q * j = d.b₀ + d.q * (d.k p + p * j) by ring] at h
  exact (hit_of_modEq d.f (hi'.mul_left hpi.symm) h).trans (Nat.mod_eq_of_lt hlt)

theorem aligned_mem_accepted (hp : p ∈ d.P) (hs : Squarefree d.q)
    (hb : d.b₀ = rep d.f d.q) (hq : p.Coprime d.q)
    (ha : (d.D : ℤ) * d.b₀ - A = d.qₐ * d.C)
    (hc : d.D.Coprime p) (he : Int.ModEq p ((d.D : ℤ) * d.f p) A)
    (hel : d.Eligible (small z ∪ x.available))
    (hF : ∀ T ∈ family d.f z m x, T ⊆ x.available)
    {v : Node} (hv : v.path.prod = p * d.q) (hmark : markedAt d.f z ε v x N m) :
    p ∈ d.accepted x.available (family d.f z m x) N z ε := by
  obtain ⟨S,hS,h⟩ := hmark
  rw [hv] at h
  have hpin := mem_pins.mpr hS
  have hsub := pin_subset hF hpin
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
  refine mem_biUnion.mpr ⟨S,hpin,mem_filter.mpr ⟨hp,?_⟩⟩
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
end PrimeCover.LargeModulus
