/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SampleSlopes

@[expose] public section

/-! # Thin slopes from one sample

A complete period of slopes visits every vector of hit classes once.
The finite interval of slopes is covered by at most p/M + 1 such periods.
No equidistribution hypothesis on the prescribed classes is used.
-/

noncomputable section
open Finset
namespace PrimeCover.LargeModulus
open SieveTree SieveTree.Frozen Sampling NullModel
open scoped Classical

namespace Slopes
variable {i q r p b c s t : ℕ} {T : Finset ℕ} {f : ℕ → ℕ}

theorem hit_injective (hp : i.Prime) (hq : q.Coprime i)
    (he : hit f b q s p i = hit f b q t p i) : s ≡ t [MOD i] := by
  let _ : NeZero i := ⟨hp.ne_zero⟩
  have hh := (ZMod.val_injective i) he
  have hm := ((LargeModulus.row (q*p) i)⁻¹).mul_right_inj.mp hh
  apply Nat.ModEq.cancel_left_of_coprime hq.symm
  apply Nat.ModEq.add_left_cancel' b
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_right_inj.mp hm)

theorem hit_change (hqp : q.Coprime i) (hrp : r.Coprime i) (hp : p.Coprime i)
    (hq : q ≡ r [MOD i]) (hb : b ≡ c [MOD i]) :
    hit f b q s p i = hit f c r s p i := by
  have he : LargeModulus.row (q*p) i = LargeModulus.row (r*p) i := by
    apply Units.ext
    rw [coe_row (hqp.mul_left hp), coe_row (hrp.mul_left hp)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hq.mul_right p)
  rw [hit, hit, he, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hb.add (hq.mul_right s))]

/-- Codomain consists of an interval number and the independent hit classes.
It already gives the required one-sided bound when the last interval is short. -/
theorem count (f : ℕ → ℕ) (b q p : ℕ) (G : (ℕ → ℕ) → Prop)
    (hp : ∀ i ∈ T, i.Prime) (hq : ∀ i ∈ T, q.Coprime i)
    (hl : ∀ x y, (∀ i ∈ T, x i = y i) → (G x ↔ G y)) :
    (((range p).filter fun s => G (hit f b q s p)).card : ℝ) ≤
      (p + modulusProd T) * mean T (fun x => if G x then 1 else 0) := by
  let M := ∏ i ∈ T, i
  let D := (draws T).filter fun x => G (extend T x)
  let y (s : ℕ) : Assignment T := fun i => hit f b q s p i.val
  have hM : 0 < modulusProd T := modulus_pos hp
  have hcast : (M:ℝ) = modulusProd T := Nat.cast_prod _ _
  have hi : ((range p).filter fun s => G (hit f b q s p)).card ≤
      ((range (p/M+1)) ×ˢ D).card := by
    refine card_le_card_of_injOn (fun s => (s/M, y s)) ?_ ?_
    · intro s hs
      obtain ⟨hs,hg⟩ := mem_filter.mp hs
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp hs).le)),mem_filter.mpr ⟨?_,?_⟩⟩
      · refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_
        let _ : NeZero i.val := ⟨(hp _ i.property).ne_zero⟩
        exact ZMod.val_lt _
      · exact (hl _ _ (fun i h => by simp [extend, y, h])).mp hg
    · intro s _ t _ he
      obtain ⟨hdiv,hval⟩ := Prod.mk.inj he
      have heq : s ≡ t [MOD M] := modEq_prod hp (fun i hi =>
        hit_injective (hp i hi) (hq i hi) (congrFun hval ⟨i,hi⟩))
      exact (Nat.div_add_mod s M).symm.trans
        ((congrArg₂ (· + ·) (congrArg (M * ·) hdiv) heq).trans (Nat.div_add_mod t M))
  rw [card_product,card_range] at hi
  have hcount : mean T (fun x => if G x then 1 else 0) = (D.card:ℝ) / modulusProd T := by
    rw [mean, sum_boole]
  have hmult : ((p/M + 1 : ℕ):ℝ) * modulusProd T ≤ p + modulusProd T := by
    rw [← hcast, ← Nat.cast_mul, ← Nat.cast_add]
    apply Nat.cast_le.mpr
    rw [add_mul,one_mul,mul_comm]
    exact Nat.add_le_add_right (Nat.mul_div_le p M) M
  rw [hcount]
  refine (Nat.cast_le (α := ℝ) |>.mpr hi).trans ?_
  rw [Nat.cast_mul, ← mul_div_assoc, le_div_iff₀ hM, mul_right_comm]
  exact mul_le_mul_of_nonneg_right hmult (Nat.cast_nonneg _)

theorem hit_coord (f : ℕ → ℕ) (hp : p.Prime) (hs : Squarefree q)
    (hc : p.Coprime q) (hi : i.Prime) (hpi : p.Coprime i) (hqi : q.Coprime i) :
    hit f (rep f q) q (coord f q p) p i = coord f (p*q) i := by
  have hsf := (Nat.squarefree_mul hc).mpr ⟨hp.squarefree,hs⟩
  obtain ⟨hlt,hj⟩ := coord_spec f hsf (hpi.symm.mul_right hqi.symm) hi.pos
  let j := coord f (p*q) i
  have h := (hj j).mpr (Nat.ModEq.refl _)
  rw [rep_mul f hs hc hp,
    show rep f q + q * coord f q p + p*q*j = rep f q + q*(coord f q p + p*j) by ring] at h
  exact (hit_of_modEq f (hqi.mul_left hpi) h).trans (Nat.mod_eq_of_lt hlt)

/-- All prescribed pairs with the same residues give incidences on the
same list. No assumption on the distribution of the actual slopes occurs. -/
theorem refinement (f : ℕ → ℕ) (q : ℕ) (G : (ℕ → ℕ) → Prop)
    (hT : ∀ i ∈ T, i.Prime) (hl : ∀ x y, (∀ i ∈ T, x i = y i) → (G x ↔ G y)) :
    ∃ L : ℕ → Finset ℤ,
      (∀ p : ℕ, ((L p).card : ℝ) ≤
        (p + modulusProd T) * mean T (fun x => if G x then 1 else 0)) ∧
      ∀ p r : ℕ, p.Prime → Squarefree r → p.Coprime r →
        (∀ i ∈ T, p.Coprime i ∧ r.Coprime i) →
        r ≡ q [MOD ∏ i ∈ T, i] → rep f r ≡ rep f q [MOD ∏ i ∈ T, i] →
        G (coord f (p*r)) →
        ∃ s ∈ L p, ((rep f r):ZMod p) = f p - (s:ZMod p)*r := by
  let D (p : ℕ) := (range p).filter fun s => G (hit f (rep f q) q s p)
  let L (p : ℕ) : Finset ℤ :=
    if ∀ i ∈ T, q.Coprime i then (D p).image Nat.cast else ∅
  refine ⟨L,?_,?_⟩
  · intro p
    by_cases hq : ∀ i ∈ T, q.Coprime i
    · dsimp only [L]
      rw [ite_eq_left hq]
      exact (Nat.cast_le.mpr card_image_le).trans (count f (rep f q) q p G hT hq hl)
    · dsimp only [L]
      rw [ite_eq_right hq, card_empty, Nat.cast_zero]
      exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) (modulus_pos hT).le)
        (div_nonneg (sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (modulus_pos hT).le)
  · intro p r hp hs hc hcop hr hb hg
    have hq (i : ℕ) (hi : i ∈ T) : q.Coprime i := by
      have he := (hr.of_dvd (dvd_prod_of_mem id hi)).gcd_eq
      exact he.symm.trans (hcop i hi).2
    let k := coord f r p
    have hx : G (hit f (rep f q) q k p) := by
      refine (hl _ _ ?_).mp hg
      intro i hi
      have hd := dvd_prod_of_mem id hi
      exact (hit_coord f hp hs hc (hT i hi) (hcop i hi).1 (hcop i hi).2).symm.trans
        (hit_change (hcop i hi).2 (hq i hi) (hcop i hi).1 (hr.of_dvd hd) (hb.of_dvd hd))
    refine ⟨(k:ℤ), ?_, ?_⟩
    · dsimp only [L]
      rw [ite_eq_left hq]
      exact mem_image_of_mem Nat.cast (show k ∈ D p from mem_filter.mpr
        ⟨mem_range.mpr (coord_spec f hs hc hp.pos).1, hx⟩)
    · have h := (coord_spec f hs hc hp.pos).2 k |>.mpr (Nat.ModEq.refl _)
      rw [← ZMod.natCast_eq_natCast_iff] at h
      push_cast at h ⊢
      rw [← h]
      ring

end Slopes
end PrimeCover.LargeModulus
