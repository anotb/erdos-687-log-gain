/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusTransfer

@[expose] public section

/-! # The independent main term of a prescribed event

The local avoidance density is one minus the number of *distinct*
excluded residues divided by the prime. A complete exclusion gives
zero. Repeated equal residues and the prime 2 need no exception.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open NullModel LargeModulus

variable {B E Q D : Finset ℕ} {r : ℕ → ℕ}

def forbidden (D : Finset ℕ) (p : ℕ) := D.image fun j => j % p

def avoidance (B D : Finset ℕ) :=
  ∏ p ∈ B, (1 - (forbidden D p).card / (p:ℝ))

theorem mean_coords (B : Finset ℕ) (g : ℕ → ℕ → Prop) [∀ p, DecidablePred (g p)] :
    mean B (fun a => if ∀ p ∈ B, g p (a p) then 1 else 0) =
      ∏ p ∈ B, ((range p).filter (g p)).card / (p:ℝ) := by
  let f (p : B) (n : ℕ) := if g p n then (1:ℝ) else 0
  have hval (a : Assignment B) :
      (if ∀ p ∈ B, g p (extend B a p) then (1:ℝ) else 0) = ∏ p : B, f p (a p) := by
    split
    next h =>
      symm
      refine prod_eq_one fun p _ => ite_eq_left ?_
      simpa [extend, p.property] using h p p.property
    next h =>
      push Not at h
      obtain ⟨p,hp,hg⟩ := h
      symm
      refine prod_eq_zero (mem_univ (⟨p,hp⟩:B)) (ite_eq_right ?_)
      simpa [extend,hp] using hg
  unfold mean draws
  simp_rw [hval]
  rw [← prod_univ_sum (fun i : B => range i.val) f, prod_div_distrib, modulusProd]
  have hf (p : B) : ∑ n ∈ range p.val, f p n = ((range p.val).filter (g p)).card :=
    sum_boole _ _
  simp_rw [hf]
  rw [prod_coe_sort B (fun i => (((range i).filter (g i)).card : ℝ))]

theorem mean_hits (he : ∀ p ∈ E, p.Prime) (hq : Q ⊆ E)
    (hr : ∀ i ∈ Q, r i < i) :
    mean E (fun b => if ∀ p ∈ Q, b p = r p then 1 else 0) = 1 / modulusProd Q := by
  have hlocal (a b : ℕ → ℕ) (h : ∀ p ∈ Q, a p = b p) :
      (if ∀ p ∈ Q, a p = r p then (1:ℝ) else 0) =
      (if ∀ p ∈ Q, b p = r p then 1 else 0) := by
    have hh : (∀ p ∈ Q, a p = r p) ↔ (∀ p ∈ Q, b p = r p) :=
      forall_congr' fun p => forall_congr' fun hp => by rw [h p hp]
    simp only [hh]
  rw [mean_restrict he hq _ hlocal, mean_coords Q (fun p n => n = r p), prod_div_distrib,
    modulusProd]
  congr 1
  refine prod_eq_one fun p hp => ?_
  rw [natCast_card_filter, sum_ite_eq', ite_eq_left (mem_range.mpr (hr p hp))]

theorem mean_avoid (hb : ∀ p ∈ B, p.Prime) (D : Finset ℕ) :
    mean B (fun a => if ∀ j ∈ D, ∀ p ∈ B, a p ≠ j % p then 1 else 0) = avoidance B D := by
  have he (a : ℕ → ℕ) :
      (∀ j ∈ D, ∀ p ∈ B, a p ≠ j % p) ↔ ∀ p ∈ B, a p ∉ forbidden D p := by
    constructor
    · intro h p hp ha
      obtain ⟨j,hj,heq⟩ := mem_image.mp ha
      exact h _ hj p hp heq.symm
    · intro h j hj p hp heq
      exact h p hp (mem_image.mpr ⟨j,hj,heq.symm⟩)
  have hfun : (fun a : ℕ → ℕ => if ∀ j ∈ D, ∀ p ∈ B, a p ≠ j % p then (1:ℝ) else 0) =
      (fun a => if ∀ p ∈ B, a p ∉ forbidden D p then 1 else 0) := by
    funext a
    simp only [he]
  rw [hfun, mean_coords B (fun p n => n ∉ forbidden D p), avoidance]
  refine prod_congr rfl fun p hp => ?_
  have hs : forbidden D p ⊆ range p := by
    intro n hn
    obtain ⟨j,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.mod_lt _ (hb p hp).pos)
  have hf : (range p).filter (fun n => n ∉ forbidden D p) = range p \ forbidden D p := by
    ext n
    simp
  rw [hf, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs), card_range,
    sub_div, div_self (Nat.cast_ne_zero.mpr (hb p hp).ne_zero)]

theorem uniform_cylinder (hb : ∀ p ∈ B, p.Prime) (he : ∀ p ∈ E, p.Prime)
    (hq : Q ⊆ E) (hr : ∀ i ∈ Q, r i < i) (D : Finset ℕ) :
    (Law.uniform B E).prob (cylinder B D Q r) = avoidance B D / modulusProd Q := by
  let a := fun x : ℕ → ℕ => ∀ j ∈ D, ∀ p ∈ B, x p ≠ j % p
  have hh (x : ℕ → ℕ) :
      mean E (fun y => if cylinder B D Q r (x,y) then 1 else 0) =
      (if a x then (1:ℝ) else 0) * (1 / modulusProd Q) := by
    by_cases ha : a x
    · rw [ite_eq_left ha, one_mul, ← mean_hits he hq hr]
      unfold a at ha
      congr 1
      funext y
      by_cases h : ∀ p ∈ Q, y p = r p
      · rw [ite_eq_left (show cylinder B D Q r (x,y) from ⟨ha,h⟩), ite_eq_left h]
      · rw [ite_eq_right (show ¬cylinder B D Q r (x,y) from fun hc => h hc.2), ite_eq_right h]
    · rw [ite_eq_right ha, zero_mul]
      refine Eq.trans ?_ (mean_const he 0)
      congr 1
      funext y
      exact ite_eq_right fun hc => ha hc.1
  change mean B (fun x => mean E (fun y => if cylinder B D Q r (x,y) then 1 else 0)) = _
  simp_rw [hh]
  rw [← mean_avoid hb D, mean, mean, ← sum_mul]
  unfold a
  ring

theorem uniform_invalid (B E D : Finset ℕ) (hq : Q ⊆ E) (hr : ¬∀ i ∈ Q, r i < i) :
    (Law.uniform B E).prob (cylinder B D Q r) = 0 := by
  push Not at hr
  obtain ⟨i,hi,hg⟩ := hr
  have hn (x : ℕ → ℕ) (y : Assignment E) (hy : y ∈ draws E) :
      ¬cylinder B D Q r (x,extend E y) := by
    intro hc
    have he : extend E y i < i := by
      rw [extend, dite_eq_left (hq hi)]
      exact mem_range.mp (Fintype.mem_piFinset.mp hy ⟨i,hq hi⟩)
    exact (hg.not_gt ((hc.2 i hi) ▸ he))
  unfold Law.prob Law.uniform mean
  refine div_eq_zero_iff.mpr (Or.inl (sum_eq_zero fun x _ =>
    div_eq_zero_iff.mpr (Or.inl (sum_eq_zero fun y hy => ite_eq_right (hn _ y hy)))))

end SmallModulus

end PrimeCover.Sampling
