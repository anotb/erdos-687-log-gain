/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.InverseGeometry
public import PrimeCover.SampleSlopes

@[expose] public section

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosCofactorChoices ErdosInverseCells ErdosInverseBoxHeight ErdosInversePrimeBin
open LogarithmicBinScale LogarithmicBinPartition
open ErdosInverseAlignment ErdosInverseStructured
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Boxes LargeModulus
open ErdosPrimitiveIntercept
variable {K F p q : ℕ} {a z ξ α C c ε : ℝ} {f : ℕ → ℕ} {U : Box}
  {W : Window K a z ξ α f U}

def candidates (W : Window K a z ξ α f U) (c : ℝ) : RationalList :=
  (sourceRationalList W.P (fun p => (f p : ℤ)) W.V W.R (sourceZ z) (c/4)).image
    fun r => (r.num,r.den)

theorem supported_candidate (hV : 0 ≤ W.V) (hR : 0 ≤ W.R)
    {v : ℤ × ℕ} (h : v ∈ candidates W c) : W.supported v := by
  obtain ⟨r, hr, rfl⟩ := mem_image.mp h
  have hn := ((mem_sourceRationalList W.P _ hV hR r).mp hr).1
  refine ⟨r.pos, r.reduced, ?_⟩
  rw [Nat.cast_natAbs, Int.cast_abs] at hn
  exact hn

theorem bad_candidate (h : ¬ ∃ v ∈ candidates W c, W.captures v p q) :
    Nonstructured W.P (fun p => (f p : ℤ)) W.V W.R (sourceZ z) (c/4) p q := by
  rintro ⟨r,hr,hp,hq⟩
  refine h ⟨_, mem_image_of_mem (fun r : ℚ => (r.num,r.den)) hr, (aligns_iff_modEq _ _ _).mp hp, ?_⟩
  have he : badPrimeProduct (fun p => (f p : ℤ)) r q = exceptionalFactor f r.num r.den q := by
    unfold badPrimeProduct badPrimeFactors exceptionalFactor
    apply prod_congr _ (fun _ _ => rfl)
    ext l
    rw [mem_filter, mem_filter]
    simp only [aligns_iff_modEq, LargeModulus.aligns]
  rw [he] at hq
  exact hq

def rowPoint (f : ℕ → ℕ) (q : ℕ) : ℤ × ℤ := (q, rep f q)

def scarce (W : Window K a z ξ α f U) (F : ℕ) (c : ℝ) : Prop :=
  ∀ T : ℕ → Finset ℤ, (∀ p ∈ W.P, ((T p).card:ℝ) ≤ W.R / w z ^ F) →
    ∀ H ⊆ W.Q, (∀ q ∈ H, c * (W.P.card:ℝ) ≤
      ((nonstructuredPrimes W.P (fun p => (f p : ℤ)) T W.V W.R (sourceZ z)
        (c/4) (rowPoint f q)).card:ℝ)) → (H.card:ℝ) ≤ W.V/(sourceZ z)^4

set_option maxHeartbeats 850000 in
theorem eventual_scarce (K F : ℕ) (hC : 0 ≤ C) (hα : 0 < α) (hx : 0 < ξ) (hx1 : ξ ≤ 1) :
    ∀ᶠ z : ℝ in atTop, ∀ {a : ℝ} {f : ℕ → ℕ} {U : Box}
      (W : Window K a z ξ α f U), Geometry W C → ∀ c : ℝ,
      0 < c → c ≤ 1 → z ^ (α/2) ≤ c*W.R → (Real.log z)^6 ≤ c^2 * w z ^ F →
      scarce W F c := by
  filter_upwards [PrimeCover.Inverse.no_rich C (K+2) (ξ/4) α hC (by positivity)
    (by positivity) hα, source_B_bounds] with z hn hB
  intro a f U W g c hc hc' hcr hscale T hT H hHQ hrich
  obtain ⟨p,hp⟩ := W.rect.P_nonempty
  obtain ⟨q,hq⟩ := W.rect.Q_nonempty
  obtain ⟨t,ht,ht',he⟩ := g.bin
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (W.rect.squarefree q hq).ne_zero)
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (W.rect.prime p hp).pos
  have hpq : (p:ℝ)*q ≤ sourceY z := by exact_mod_cast (g.length p hp q hq).1
  have hz : 1 < z := by linarith [hn.1]
  have hR := (Real.rpow_pos_of_pos (zero_lt_one.trans hz) α).trans_le W.lower
  have hw : 0 < w z := (Real.exp_pos _).trans_le hB.1
  have hpr : (p:ℝ) ≤ 2*W.R := (W.width p hp).2.trans (by nlinarith)
  have hrange := (g.range q hq).2.trans (Real.rpow_le_rpow (by positivity)
    (add_le_add le_rfl hx1) (mul_nonneg hC (Real.log_nonneg hB.2.1)))
  have hline := hn.2 W.V W.R p q t c hc hc' hcr hp' hq' hpq (g.range q hq).1
    hrange W.lower g.upper ht (ht'.trans hx1) hpr (g.length p hp q hq).2 (fun p => (f p : ℤ)) T
  rw [← he] at hline
  have hL := Real.log_pos hz
  have hthin : (∑ p ∈ W.P, ((T p).card:ℝ)) ≤
      W.P.card * (c^2*W.R) / (Real.log z)^6 := by
    apply (sum_le_sum hT).trans
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left hscale (show 0 ≤ (W.P.card:ℝ)*W.R by positivity)).trans_eq
      (by ring)
  by_contra! htall
  let X := H.image (rowPoint f)
  have hi : Set.InjOn (rowPoint f) (H : Set ℕ) := by
    intro x hx y hy heq
    exact Int.ofNat_inj.mp (congrArg Prod.fst heq)
  apply hline hthin X
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    have hj' := W.rect.squarefree j (hHQ hj)
    have hpos : 0 < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj'.ne_zero)
    have hbound := (one_le_div hpos).mp (g.range j (hHQ hj)).1
    simp only [ErdosConvexGraph.InSquare, rowPoint, Int.cast_natCast]
    exact ⟨⟨hpos.le,hbound⟩,Nat.cast_nonneg _,(Nat.cast_le.mpr (rep_spec f hj').upper).trans hbound⟩
  · intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact congrArg (rowPoint f) (Int.ofNat_inj.mp hxy)
  · unfold X
    rw [card_image_of_injOn hi]
    exact htall.le
  · intro v hv l hl
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    simp only [rowPoint,Int.toNat_natCast] at hl
    simpa only [rowPoint, Int.cast_natCast] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((rep_spec f (W.rect.squarefree _ (hHQ hj))).hits l hl)
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact hrich j hj

end PrimeCover.SieveTree.Frozen.Source
