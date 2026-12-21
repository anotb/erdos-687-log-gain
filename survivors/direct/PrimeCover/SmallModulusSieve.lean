/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusProgression

@[expose] public section

/-! # A quantitative sieve criterion for the progression bounds

After the progression substitution, a dimension-two fundamental lemma
suffices. A crude elementary lower bound w⁻³ for the nonzero local
density is affordable because the required height is a freely chosen
fixed power of w.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open LargeModulus

def localProduct (B : Finset ℕ) (J : Exclusions) : ℝ :=
  ∏ p ∈ B, (1 - (J p).card / (p:ℝ))

def weight (H : ℕ) (Y : ℝ) : ℝ := H / (Y * H.totient)

def SieveEstimate : Prop :=
  ∀ W s : ℝ, 2 ≤ W → 480024 ≤ s → ∀ H : ℕ, 0 < H → ∀ B : Finset ℕ,
    (∀ p ∈ B, p.Prime ∧ (p:ℝ) ≤ W ∧ H.Coprime p) →
    ∀ b c : ℝ, b ≤ c → ∀ J : Exclusions,
    (∀ p ∈ B, (J p).card ≤ 2) → (∀ p ∈ B, (J p).card < p) →
    |((sifted H b c B J).card:ℝ) - ((c-b)*(H.totient/(H:ℝ)))*localProduct B J| ≤
      ((c-b)*(H.totient/(H:ℝ)))*localProduct B J*Real.exp (-s/96) +
        4*(H.divisors.card:ℝ)*(W^s)^2

variable {H p d n : ℕ} {B Q P : Finset ℕ} {J : Exclusions} {W Y s U ζ b c : ℝ}

theorem weight_pos (hh : 0 < H) (hy : 0 < Y) : 0 < weight H Y :=
  div_pos (Nat.cast_pos.mpr hh) (mul_pos hy (Nat.cast_pos.mpr (Nat.totient_pos.mpr hh)))

theorem local_bound (hp : p.Prime) (hj : (J p).card ≤ 2) (hj' : (J p).card < p) :
    (1 - 1/(p:ℝ)) ^ 3 ≤ 1 - (J p).card / (p:ℝ) := by
  by_cases h : p = 2
  · subst p
    have hle : ((J 2).card:ℝ) ≤ 1 := by exact_mod_cast (show (J 2).card ≤ 1 by omega)
    push_cast
    linarith
  · have hge : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    have h₂ : ((J p).card:ℝ) ≤ 2 := by exact_mod_cast hj
    have hp' : 0 < (p:ℝ) := by linarith
    refine le_trans ?_ (sub_le_sub_left (div_le_div_of_nonneg_right h₂ hp'.le) _)
    field_simp
    nlinarith

theorem local_lower {z : ℝ} (hw : 1 ≤ w z) (hb : B ⊆ LargeModulus.small z)
    (hj : ∀ p ∈ B, (J p).card ≤ 2) (hj' : ∀ p ∈ B, (J p).card < p) :
    1 / (w z)^3 ≤ localProduct B J := by
  have hpos (p) (hp : p ∈ LargeModulus.small z) : 0 ≤ 1 - 1/(p:ℝ) := by
    have hgt : (1:ℝ) < p := by exact_mod_cast (small_prime _ hp).one_lt
    exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hgt)).mpr hgt.le)
  have hl := (euler_lower hw).trans (prod_le_prod_of_subset_of_le_one₀ hb hpos
    (fun p _ _ => sub_le_self _ (by positivity)))
  rw [← one_pow 3, ← div_pow]
  refine (pow_le_pow_left₀ (div_nonneg zero_le_one (zero_le_one.trans hw)) hl 3).trans ?_
  rw [← prod_pow]
  exact prod_le_prod₀ (fun p hp => pow_nonneg (hpos p (hb hp)) _) fun p hp =>
    local_bound (small_prime _ (hb hp)) (hj p hp) (hj' p hp)

theorem vanished {M : Finset ℤ} (hp : p.Prime) (hb : p ∈ B)
    (hj : p ≤ (J p).card) (Q : Finset ℕ) (v : ℕ) :
    mainTerm B Q J = 0 ∧ progression M B Q J v = ∅ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hcard := (card_le_univ (J p)).trans_eq (ZMod.card p)
  have heq := le_antisymm hcard hj
  have hu := eq_univ_of_card (J p) (heq.trans (ZMod.card p).symm)
  constructor
  · have hzero : 1 - (J p).card/(p:ℝ) = 0 := by
      rw [heq, div_self (Nat.cast_ne_zero.mpr hp.ne_zero), sub_self]
    rw [mainTerm, prod_eq_zero hb hzero, zero_div]
  · refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
    exact (mem_filter.mp ht).2.1 p hb (hu.symm ▸ mem_univ _)

theorem SieveEstimate.progression_bound (hs : SieveEstimate) {z : ℝ} (hw : 2 ≤ w z)
    (hs' : 480024 ≤ s) (hh : 0 < H) (hb : B ⊆ LargeModulus.small z)
    (hc : ∀ p ∈ B, H.Coprime p) (hbc : b ≤ c) (hq : ∀ p ∈ Q, p.Prime)
    (hcop : ∀ p ∈ Q, H.Coprime p) (hd : Disjoint B Q)
    (hj : ∀ p ∈ B, (J p).card ≤ 2) (hj' : ∀ p ∈ B, (J p).card < p) (v : ℕ) :
    |((progression (intervalUnits H b c) B Q J v).card:ℝ) -
      ((c-b)*(H.totient/(H:ℝ)))*mainTerm B Q J| ≤
      ((c-b)*(H.totient/(H:ℝ)))*mainTerm B Q J*Real.exp (-s/96) +
        4*(H.divisors.card:ℝ)*(w z^s)^2 := by
  obtain ⟨b',c',J',hy,hcard,hcount⟩ := progression_reduce hq hcop
    (fun p h => small_prime p (hb h)) hd J v b c
  have hbc' : b' ≤ c' := sub_nonneg.mp
    ((div_nonneg (sub_nonneg.mpr hbc) (modulus_pos hq).le).trans hy.ge)
  have hw₁ : 1 ≤ w z := by linarith
  have h := hs _ _ hw hs' H hh B (fun p h => ⟨small_prime p (hb h),
    small_le hw₁ _ (hb h),hc p h⟩) b' c' hbc' J'
      (fun p h => (hcard p).le.trans (hj p h))
      (fun p h => (hcard p).trans_lt (hj' p h))
  have heq : (c'-b') * (H.totient/(H:ℝ)) * localProduct B J' =
      (c-b) * (H.totient/(H:ℝ)) * mainTerm B Q J := by
    simp only [hy,localProduct,mainTerm,hcard]
    ring
  rw [hcount, ← heq]
  exact h

theorem relative_count {r x v e u : ℝ}
    (hx : 0 < x) (hv : 0 ≤ v) (he : e ≤ ζ/2) (hu : x*u ≤ ζ/2*v)
    (h : |r - x⁻¹*v| ≤ x⁻¹*v*e + u) :
    (1-ζ)*v ≤ x*r ∧ x*r ≤ (1+ζ)*v := by
  have h' := mul_le_mul_of_nonneg_left h hx.le
  have hl : |x*r-v| ≤ v*e + x*u := by
    have heq : x*r-v = x*(r-x⁻¹*v) := by rw [mul_sub, mul_inv_cancel_left₀ hx.ne']
    rw [heq, abs_mul, abs_of_pos hx]
    refine h'.trans_eq ?_
    rw [mul_add, ← mul_assoc, mul_inv_cancel_left₀ hx.ne']
  obtain ⟨h₁,h₂⟩ := abs_le.mp hl
  have ht := mul_le_mul_of_nonneg_left he hv
  constructor <;> linarith

theorem SieveEstimate.bounds (hs : SieveEstimate) {z : ℝ} (hw : 2 ≤ w z)
    (hs' : 480024 ≤ s) (hh : 0 < H) (hb : B ⊆ LargeModulus.small z)
    (hc : ∀ p ∈ B, H.Coprime p) (hbc : b < c) (hp : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, H.Coprime p) (hd : Disjoint B P)
    (hdim : ∀ _ ∈ B, d ≤ 2) (hζ : 0 ≤ ζ) (hexp : Real.exp (-s/96) ≤ ζ/2)
    (hsize : ∀ Q ⊆ P, Q.card ≤ n → modulusProd Q ≤ U)
    (hcost : 4 * (H.divisors.card:ℝ) * (H:ℝ) / ((c-b)*H.totient) *
      (w z ^ s)^2 * w z^3 * U ≤ ζ/2) :
    ProgressionBounds (intervalUnits H b c) (weight H (c-b)) B P d n (1-ζ) (1+ζ) := by
  intro Q hq hq' J hj v
  have hw₁ : 1 ≤ w z := by linarith
  have hw₀ := zero_lt_one.trans_le hw₁
  have hq₀ : 0 < modulusProd Q := modulus_pos (fun p h => hp p (hq h))
  by_cases hfull : ∀ p ∈ B, (J p).card < p
  · have h2 := fun p h => (hj p h).trans (hdim p h)
    have haux := hs.progression_bound hw hs' hh hb hc hbc.le (fun p h => hp p (hq h))
      (fun p h => hcop p (hq h)) (Disjoint.mono_right hq hd) h2 hfull v
    have hrel : (1:ℝ)/(w z)^3 / modulusProd Q ≤ mainTerm B Q J :=
      div_le_div_of_nonneg_right (local_lower hw₁ hb h2 hfull) hq₀.le
    have ht := weight_pos hh (sub_pos.mpr hbc)
    have hlu : 0 ≤ mainTerm B Q J := (by positivity : 0 ≤ (1:ℝ)/(w z)^3 / modulusProd Q).trans hrel
    have hwt : (c-b) * (H.totient/(H:ℝ)) = (weight H (c-b))⁻¹ := by
      rw [weight, inv_div, mul_div_assoc]
    rw [hwt] at haux
    refine relative_count ht hlu hexp ?_ haux
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hrel (by positivity : 0 ≤ ζ/2))
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one, le_div_iff₀ hq₀, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hcost
    have hφ := Nat.totient_pos.mpr hh
    have hy := sub_pos.mpr hbc
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsize Q hq hq') (by positivity))
    unfold weight
    exact le_of_eq (by ring)
  · push Not at hfull
    obtain ⟨p,hp',hfull⟩ := hfull
    obtain ⟨hz,he⟩ := vanished (M := intervalUnits H b c) (small_prime p (hb hp'))
      hp' hfull Q v
    rw [hz,he]
    simp

theorem ProgressionBounds.pin {M : Finset ℤ} {X : ℝ}
    (hs : ProgressionBounds M X ∅ P d n (1-ζ) (1+ζ)) (hz : ζ ≤ 1) :
    ProgressionBounds M X ∅ P d n 0 2 := by
  intro Q hq hq' J hj v
  obtain ⟨h₁,h₂⟩ := hs Q hq hq' J hj v
  have h₀ : 0 ≤ mainTerm ∅ Q J := by simp [mainTerm,modulusProd]; positivity
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith : 0 ≤ 1-ζ) h₀).trans h₁,
    h₂.trans (mul_le_mul_of_nonneg_right (by linarith) h₀)⟩

end SmallModulus

end PrimeCover.Sampling
