/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusRows

@[expose] public section

/-! # Reduction of sparse comparison to one progression with exclusions

On primes p not dividing H, a fixed unit pattern prescribes an offset
a(p). The hit coordinate is (a(p) − t)/H modulo p. Each required hit
therefore prescribes one residue of the integer t, while the avoidance
of d positions excludes at most d residues, with equality precisely
when their original residues were distinct.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open NullModel LargeModulus

abbrev Offsets := (p : ℕ) → ZMod p
abbrev Exclusions := (p : ℕ) → Finset (ZMod p)

def decode (H : ℕ) (a : Offsets) (t : ℤ) (p : ℕ) :=
  ((↑(LargeModulus.row H p)⁻¹ : ZMod p) * (a p - t)).val

def excluded (H : ℕ) (a : Offsets) (D : Finset ℕ) (p : ℕ) : Finset (ZMod p) :=
  (forbidden D p).image fun j : ℕ => a p - (H : ZMod p) * j

variable {H p j : ℕ} {D Q B P : Finset ℕ} {r : ℕ → ℕ}

theorem decode_iff (hc : H.Coprime p) (hp : p.Prime) (hj : j < p)
    (a : Offsets) (t : ℤ) :
    decode H a t p = j ↔ (t : ZMod p) = a p - (H : ZMod p) * j := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have he (x : ZMod p) : x.val = j ↔ x = j := by
    rw [← (ZMod.val_injective p).eq_iff, ZMod.val_natCast_of_lt hj]
  rw [decode, he, ← (LargeModulus.row H p).mul_right_inj, Units.mul_inv_cancel_left,
    coe_row hc]
  constructor <;> intro h <;> linear_combination -h

theorem forbidden_lt (hp : p.Prime) (hj : j ∈ forbidden D p) : j < p := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hj
  exact Nat.mod_lt _ hp.pos

theorem excluded_card (hc : H.Coprime p) (hp : p.Prime) (a : Offsets) (D : Finset ℕ) :
    (excluded H a D p).card = (forbidden D p).card := by
  unfold excluded
  refine card_image_iff.mpr fun i hi j hj heq => ?_
  have h : (H : ZMod p) * i = (H : ZMod p) * j := sub_right_injective heq
  rw [← coe_row hc, Units.mul_right_inj] at h
  exact (ZMod.val_natCast_of_lt (forbidden_lt hp hi)).symm.trans
    ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (forbidden_lt hp hj)))

theorem excluded_iff (hc : H.Coprime p) (hp : p.Prime) (a : Offsets) (D : Finset ℕ) (t : ℤ) :
    (t : ZMod p) ∉ excluded H a D p ↔ ∀ j ∈ D, decode H a t p ≠ j % p := by
  constructor
  · intro h j hj heq
    exact h (mem_image.mpr ⟨j % p, mem_image.mpr ⟨j,hj,rfl⟩,
      ((decode_iff hc hp (Nat.mod_lt _ hp.pos) a t).mp heq).symm⟩)
  · intro h ht
    obtain ⟨i,hi,heq⟩ := mem_image.mp ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact h j hj ((decode_iff hc hp (Nat.mod_lt _ hp.pos) a t).mpr heq.symm)

theorem progression_iff (hp : ∀ p ∈ Q, p.Prime) (t : ℤ) (v : ℕ) :
    t ≡ (v:ℤ) [ZMOD ↑(∏ p ∈ Q, p)] ↔ ∀ p ∈ Q, (t:ZMod p) = v := by
  induction Q using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | @insert i T hi ih =>
    have hp₁ := hp i (mem_insert_self _ _)
    have hp₂ : ∀ p ∈ T, p.Prime := fun p hp' => hp p (mem_insert_of_mem hp')
    have hcop : i.Coprime (∏ p ∈ T, p) := by
      refine Nat.coprime_prod_right_iff.mpr fun p hp' => ?_
      exact (Nat.coprime_primes hp₁ (hp₂ p hp')).mpr fun h => hi (h.symm ▸ hp')
    rw [prod_insert hi, Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul
      (by simpa only [Int.natAbs_natCast] using hcop : (i:ℤ).natAbs.Coprime ((∏ p ∈ T, p : ℕ) : ℤ).natAbs),
      ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ih hp₂, forall_mem_insert]

theorem prescribed (hp : ∀ p ∈ Q, p.Prime) (hc : ∀ p ∈ Q, H.Coprime p)
    (hr : ∀ p ∈ Q, r p < p) (a : Offsets) :
    ∃ v : ℕ, ∀ t : ℤ, (∀ p ∈ Q, decode H a t p = r p) ↔
      t ≡ (v:ℤ) [ZMOD ↑(∏ p ∈ Q, p)] := by
  let u := fun p => (a p - (H:ZMod p) * r p).val
  obtain ⟨v,hv⟩ := crt_lift hp u
  refine ⟨v, fun t => ?_⟩
  rw [progression_iff hp]
  refine forall_congr' fun p => forall_congr' fun h => ?_
  let _ : NeZero p := ⟨(hp p h).ne_zero⟩
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hv p h)
  unfold u at he
  rw [ZMod.natCast_zmod_val] at he
  rw [decode_iff (hc p h) (hp p h) (hr p h), he]

def progression (M : Finset ℤ) (B Q : Finset ℕ) (J : Exclusions) (v : ℕ) :=
  M.filter fun t => (∀ p ∈ B, (t:ZMod p) ∉ J p) ∧ t ≡ (v:ℤ) [ZMOD ↑(∏ p ∈ Q, p)]

def mainTerm (B Q : Finset ℕ) (J : Exclusions) :=
  (∏ p ∈ B, (1 - (J p).card / (p:ℝ))) / modulusProd Q

/-- A purely one-integer sieve estimate. It has no reference to the
sampling test, the pin, the rational or the fixed unit pattern. -/
def ProgressionBounds (M : Finset ℤ) (X : ℝ) (B P : Finset ℕ) (d n : ℕ) (lo hi : ℝ) :=
  ∀ Q ⊆ P, Q.card ≤ n → ∀ J : Exclusions, (∀ p ∈ B, (J p).card ≤ d) → ∀ v : ℕ,
    lo * mainTerm B Q J ≤ X * (progression M B Q J v).card ∧
    X * (progression M B Q J v).card ≤ hi * mainTerm B Q J

theorem ProgressionBounds.counts {Ω : Type} {W : Finset Ω} {M : Finset ℤ}
    {X lo hi : ℝ} {d n : ℕ} (hs : ProgressionBounds M X B P d n lo hi)
    (hw : W.Nonempty) (hb : ∀ p ∈ B, p.Prime ∧ H.Coprime p)
    (hp : ∀ p ∈ P, p.Prime ∧ H.Coprime p) (a : Ω → Offsets) (N : ℕ) :
    Counts W M (fun u => decode H (a u)) X B P N d n lo hi := by
  refine ⟨hw,?_,?_⟩
  · intro u _ t _ p h
    let _ : NeZero p := ⟨(hp p h).1.ne_zero⟩
    exact ZMod.val_lt _
  intro u _ D _ hd Q hq hq' r hr
  obtain ⟨v,hv⟩ := prescribed (H := H) (fun p h => (hp p (hq h)).1)
    (fun p h => (hp p (hq h)).2) hr (a u)
  let J := excluded H (a u) D
  have hcard (p) (h : p ∈ B) : (J p).card = (forbidden D p).card :=
    excluded_card (hb p h).2 (hb p h).1 _ _
  have hset : (M.filter fun t =>
      cylinder B D Q r (decode H (a u) t,decode H (a u) t)) = progression M B Q J v := by
    ext t
    rw [mem_filter, progression, mem_filter, cylinder, ← hv t]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    constructor
    · intro ha p h
      exact (excluded_iff (hb p h).2 (hb p h).1 _ _ _).mpr fun j hj => ha j hj p h
    · intro ha j hj p h
      exact (excluded_iff (hb p h).2 (hb p h).1 _ _ _).mp (ha p h) j hj
  have hmain : mainTerm B Q J = avoidance B D / modulusProd Q := by
    rw [mainTerm, avoidance]
    refine congrArg (· / modulusProd Q) (prod_congr rfl fun p h => ?_)
    rw [hcard p h]
  have hh := hs Q hq hq' J (fun p h => (hcard p h).le.trans (card_image_le.trans hd)) v
  rw [hmain] at hh
  rw [rowAmount, hset]
  exact hh

end SmallModulus

end PrimeCover.Sampling
