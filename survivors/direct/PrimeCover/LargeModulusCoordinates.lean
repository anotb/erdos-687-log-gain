/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusLaw

@[expose] public section

/-! # Congruences in an aligned bin

The residue of a hit at a test prime i solves
b₀ + q(k + pj) = f(i) modulo i. We produce it from the two pieces of
the pattern, without imposing a coprimality assumption on D at the
primes dividing H. The quantity D b₀ - qₐ C is the aligned numerator.
-/
noncomputable section
open Finset
namespace PrimeCover.LargeModulus
open Sampling NullModel

variable {H D q qₐ a b b₀ p i k : ℕ} {C m : ℤ} {T : Finset ℕ}

def hit (f : ℕ → ℕ) (b₀ q k p i : ℕ) : ℕ :=
  ((↑(row (q * p) i)⁻¹ : ZMod i) * ((f i : ZMod i) - ((b₀ + q * k : ℕ) : ZMod i))).val

theorem hit_of_modEq (f : ℕ → ℕ) (hc : (q * p).Coprime i) {j : ℕ}
    (he : b₀ + q * (k + p * j) ≡ f i [MOD i]) :
    hit f b₀ q k p i = j % i := by
  rw [← ZMod.natCast_eq_natCast_iff] at he
  have h : (f i : ZMod i) - ((b₀ + q * k : ℕ) : ZMod i) =
      (row (q * p) i : ZMod i) * j := by
    rw [coe_row hc, ← he]
    push_cast
    ring
  rw [hit, h, Units.inv_mul_cancel_left, ZMod.val_natCast]

theorem crt_lift (hp : ∀ i ∈ T, i.Prime) (f : ℕ → ℕ) :
    ∃ r : ℕ, ∀ i ∈ T, r ≡ f i [MOD i] := by
  let _ : ∀ i : T, NeZero i.val := fun i => ⟨(hp _ i.property).ne_zero⟩
  obtain ⟨x, hx⟩ := (residues_bijective hp).surjective (fun i : T => (f i.val : ZMod i.val))
  exact ⟨x.val, fun i hi => (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrFun hx ⟨i, hi⟩)⟩

/-- Every simultaneous solution of the two affine equations gives the
original congruence, including when the rational denominator is singular
at some of the test primes. -/
theorem align_modEq (hD : D.Coprime b) (hq : q.Coprime a) (ha : qₐ.Coprime b)
    (hp : p.Coprime b) (hd : D * q = qₐ * H)
    (he : (p : ℤ) * m = C + H * (k : ℤ)) (hc : a.Coprime b) (r j : ℕ)
    (h₀ : (k : ZMod a) + p * j = (↑(row q a)⁻¹ : ZMod a) * (r - (b₀ : ZMod a)))
    (h₁ : (m : ZMod b) + H * j = (↑(row p b * row qₐ b)⁻¹ : ZMod b) *
      ((D : ZMod b) * (r - (b₀ : ZMod b)) + qₐ * C)) :
    b₀ + q * (k + p * j) ≡ r [MOD a * b] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc, ← ZMod.natCast_eq_natCast_iff,
    ← ZMod.natCast_eq_natCast_iff]
  constructor
  · push_cast
    rw [h₀, ← coe_row hq, Units.mul_inv_cancel_left, add_sub_cancel]
  · have hu := congrArg (fun x : ZMod b => (↑(row p b * row qₐ b) : ZMod b) * x) h₁
    rw [Units.mul_inv_cancel_left, Units.val_mul, coe_row hp, coe_row ha] at hu
    have hm := congrArg (fun z : ℤ => (z : ZMod b)) he
    have hq' := congrArg (fun z : ℕ => (z : ZMod b)) hd
    push_cast at hm hq' ⊢
    apply (ZMod.unitOfCoprime D hD).mul_right_inj.mp
    rw [ZMod.coe_unitOfCoprime]
    linear_combination hu - (qₐ : ZMod b) * hm + ((k : ZMod b) + p * j) * hq'

theorem nat_pair [NeZero a] [NeZero b] (hc : a.Coprime b) (x : Hits a b) :
    ∃ j : ℕ, ((j : ZMod a), (j : ZMod b)) = x := by
  let y := (ZMod.chineseRemainder hc).symm x
  refine ⟨y.val, ?_⟩
  calc
    _ = (ZMod.chineseRemainder hc) (y.val : ZMod (a*b)) := by rw [map_natCast]; rfl
    _ = x := by rw [ZMod.natCast_zmod_val]; exact RingEquiv.apply_symm_apply _ _

abbrev Digits (T : Finset ℕ) := (i : T) → ZMod i.val

def readDigits (T : Finset ℕ) (x : Digits T) : ℕ → ℕ :=
  extend T (fun i => (x i).val)

theorem pattern_digits [NeZero a] [NeZero b] [∀ i : T, NeZero i.val]
    (hpT : ∀ i ∈ T, i.Prime) (hc : a.Coprime b) (hT : a * b = ∏ i ∈ T, i)
    (hH : H.Coprime b) (hD : D.Coprime b) (hq : q.Coprime a) (ha : qₐ.Coprime b)
    (hd : D * q = qₐ * H)
    (b₀ : ℕ) (f : ℕ → ℕ) (k : ℕ → ℕ) (m : ℕ → ℤ) :
    ∃ g : Rows a b → Hits a b ≃ Digits T, ∀ p : ℕ, p.Coprime a → p.Coprime b →
      (p : ℤ) * m p = C + H * (k p : ℤ) → ∀ i ∈ T, q.Coprime i →
      hit f b₀ q (k p) p i =
        readDigits T (g (pattern a b k m p).1 (pattern a b k m p).2) i := by
  obtain ⟨r, hr⟩ := crt_lift hpT f
  let u := (↑(row q a)⁻¹ : ZMod a) * (r - (b₀ : ZMod a))
  let v := fun s : (ZMod b)ˣ => (↑(s * row qₐ b)⁻¹ : ZMod b) *
      ((D : ZMod b) * (r - (b₀ : ZMod b)) + qₐ * C)
  let φ := offsets u v (ZMod.unitOfCoprime H hH)
  refine ⟨fun s => (φ s).trans (hitEquiv hpT hc hT), ?_⟩
  intro p hpa hpb he i hi hqi
  obtain ⟨j, hj⟩ := nat_pair hc (φ (pattern a b k m p).1 (pattern a b k m p).2)
  obtain ⟨h₀, h₁⟩ := (prescribed_hits hH hpa u v k m j).mp hj
  have hn := align_modEq (b₀ := b₀) hD hq ha hpb hd he hc r j h₀ h₁
  have hi' : i ∣ a * b := hT.symm ▸ dvd_prod_of_mem id hi
  have hpi := (hpa.mul_right hpb).of_dvd_right hi'
  rw [hit_of_modEq f (hqi.mul_left hpi) ((hn.of_dvd hi').trans (hr i hi))]
  simp only [Equiv.trans_apply, ← hj, readDigits, extend, dite_eq_left hi,
    hitEquiv_nat, ZMod.val_natCast]

end PrimeCover.LargeModulus
