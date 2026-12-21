/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusCoordinates
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-! # Large-modulus transfer for a fixed valid sample

All constants and sample-dependent products are explicit. In particular
the sieve modulus may include primes larger than the small-prime cutoff.
-/
noncomputable section
open Finset
namespace PrimeCover.LargeModulus
open Sampling NullModel
open scoped Classical

variable {T B E S I : Finset ℕ} {F : Finset (Finset ℕ)} {N : ℕ}
  {w ε v A M : ℝ}

theorem squarefree_product (hp : ∀ i ∈ T, i.Prime) : Squarefree (∏ i ∈ T, i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T ht ih =>
    have h := hp p (mem_insert_self _ _)
    have hT := fun i (hi : i ∈ T) => hp i (mem_insert_of_mem hi)
    have hc : p.Coprime (∏ i ∈ T, i) := by
      refine Nat.coprime_prod_right_iff.mpr fun i hi => ?_
      exact (Nat.coprime_primes h (hT i hi)).mpr fun e => ht (e.symm ▸ hi)
    rw [prod_insert ht]
    exact (Nat.squarefree_mul hc).mpr ⟨h.squarefree, ih hT⟩

theorem split_primes (H : ℕ) (hp : ∀ i ∈ T, i.Prime) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b = ∏ i ∈ T, i ∧ Squarefree a ∧
      (∀ i : ℕ, i.Prime → i ∣ a → i ∣ H) ∧ b.Coprime (H * a) := by
  let U := T.filter fun i => i ∣ H
  let V := T.filter fun i => ¬ i ∣ H
  have hU := fun i (hi : i ∈ U) => hp i (mem_filter.mp hi).1
  have hV := fun i (hi : i ∈ V) => hp i (mem_filter.mp hi).1
  have hsup (i : ℕ) (hi : i.Prime) (hd : i ∣ ∏ j ∈ U, j) : i ∣ H := by
    obtain ⟨j,hj,hij⟩ := (hi.prime.dvd_finsetProd_iff id).mp hd
    rw [(Nat.prime_dvd_prime_iff_eq hi (hU j hj)).mp hij]
    exact (mem_filter.mp hj).2
  refine ⟨∏ i ∈ U, i, ∏ i ∈ V, i, prod_pos (fun i hi => (hU i hi).pos),
    prod_pos (fun i hi => (hV i hi).pos), prod_filter_mul_prod_filter_not T (fun i => i ∣ H) id,
    squarefree_product hU, hsup, Nat.coprime_prod_left_iff.mpr ?_⟩
  intro i hi
  have hip := hV i hi
  exact hip.coprime_iff_not_dvd.mpr fun h =>
    (mem_filter.mp hi).2 ((hip.dvd_mul.mp h).elim id (hsup i hip))

theorem mean_digits (T : Finset ℕ) [∀ i : T, NeZero i.val] (G : (ℕ → ℕ) → Prop) :
    ((univ.filter fun x : Digits T => G (readDigits T x)).card : ℝ) /
      Fintype.card (Digits T) = mean T (fun x => if G x then 1 else 0) := by
  have hc : (Fintype.card (Digits T) : ℝ) = modulusProd T := by
    rw [Fintype.card_pi, Nat.cast_prod]
    simp_rw [ZMod.card]
    exact prod_attach T (fun i => (i : ℝ))
  rw [← sum_boole, hc, mean]
  congr 1
  refine sum_nbij' (fun x i => (x i).val) (fun x i => (x i : ZMod i.val)) ?_
    (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro x _
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (x i).val_lt
  · intro x _
    exact funext fun i => ZMod.natCast_zmod_val (x i)
  · intro x hx
    exact funext fun i => (ZMod.val_natCast _ _).trans
      (Nat.mod_eq_of_lt (mem_range.mp (Fintype.mem_piFinset.mp hx i)))

/-- Arithmetic data of one frozen bin after imposing a temporary alignment.
P need only consist of the admissible primes. The full population n remains
in the denominator, whether or not primes dividing H have been removed. -/
structure Bin where
  P : Finset ℕ
  R : ℝ
  ξ : ℝ
  n : ℝ
  H : ℕ
  C : ℤ
  q : ℕ
  qₐ : ℕ
  b₀ : ℕ
  D : ℕ
  f : ℕ → ℕ
  k : ℕ → ℕ
  m : ℕ → ℤ
  K : ℕ
  hR : 1 < R
  hξ : 0 < ξ
  hξ' : ξ ≤ 1
  hn : ξ * R / (16 * Real.log R) ≤ n
  hP : ∀ p ∈ P, p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ R + ξ * R
  hk : ∀ p ∈ P, k p < p ∧ (p : ℤ) * m p = C + H * (k p : ℤ)
  hK : 0 < K
  hsize : 2 * |(C : ℝ)| ≤ H * R * K
  hd : D * q = qₐ * H
  hD : D ∣ H
  hq : qₐ ∣ q

namespace Bin

variable (d : Bin)

def input (p : ℕ) := hit d.f d.b₀ d.q (d.k p) p

def Eligible (U : Finset ℕ) : Prop :=
  ∀ i ∈ U, i.Prime ∧ (i : ℝ) ≤ d.R ∧ d.q.Coprime i

def Sieved (A M : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Squarefree a → (∀ i : ℕ, i.Prime → i ∣ a → i ∣ d.H) →
    b.Coprime (d.H * a) → (a : ℝ) ≤ M →
    ∃ L : Finset ℕ, (∀ l ∈ L, l.Prime ∧ (l : ℝ) ≤ d.R) ∧ RectangleBound d.H a b d.C L d.R A

def error (M : ℝ) := M ^ 2 * d.K * d.R ^ (9 / 10 : ℝ) / d.n

theorem n_pos : 0 < d.n := by
  have hr := zero_lt_one.trans d.hR
  have hl := Real.log_pos d.hR
  have hξ := d.hξ
  exact lt_of_lt_of_le (by positivity) d.hn

theorem error_nonneg (M : ℝ) : 0 ≤ d.error M := by
  have hr := zero_lt_one.trans d.hR
  have hn := d.n_pos
  unfold error
  positivity

theorem local_event (hel : d.Eligible T) (hs : d.Sieved A M) (hA : 0 ≤ A)
    (hM : modulusProd T ≤ M) (G : (ℕ → ℕ) → Prop)
    (hloc : ∀ x y, (∀ i ∈ T, x i = y i) → (G x ↔ G y)) :
    ((d.P.filter fun p => G (d.input p)).card : ℝ) / d.n ≤
      16 * A * mean T (fun x => if G x then 1 else 0) + d.error M := by
  have hp := fun i hi => (hel i hi).1
  obtain ⟨a,b,hap,hbp,hab,hsf,hsup,hb⟩ := split_primes d.H hp
  let _ : NeZero a := ⟨hap.ne'⟩
  let _ : NeZero b := ⟨hbp.ne'⟩
  let _ : ∀ i : T, NeZero i.val := fun i => ⟨(hp _ i.property).ne_zero⟩
  have hprod : ((a * b : ℕ) : ℝ) ≤ M := by rw [hab, Nat.cast_prod]; exact hM
  have ha : (a : ℝ) ≤ M := le_trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right a hbp)) hprod
  obtain ⟨L,hL,hrect⟩ := hs a b hap hbp hsf hsup hb ha
  have hc := hb.symm.of_dvd_left (dvd_mul_left a d.H)
  have hH := hb.symm.of_dvd_left (dvd_mul_right d.H a)
  have hq : d.q.Coprime (a * b) := by
    rw [hab]
    exact Nat.coprime_prod_right_iff.mpr fun i hi => (hel i hi).2.2
  have hP (p) (h : p ∈ d.P) : p.Prime ∧ d.R < (p : ℝ) ∧ p.Coprime a ∧ p.Coprime b := by
    obtain ⟨hp',hRp,_⟩ := d.hP p h
    have hc' : p.Coprime (a * b) := by
      rw [hab]
      refine Nat.coprime_prod_right_iff.mpr fun i hi =>
        (Nat.coprime_primes hp' (hp i hi)).mpr ?_
      exact fun e => (ne_of_lt ((hel i hi).2.1.trans_lt hRp)) (congrArg Nat.cast e.symm)
    exact ⟨hp',hRp,hc'.of_dvd_right (dvd_mul_right _ _),hc'.of_dvd_right (dvd_mul_left _ _)⟩
  obtain ⟨g,hg⟩ := pattern_digits (C := d.C) hp hc hab hH (hH.of_dvd_left d.hD)
    (hq.of_dvd_right (dvd_mul_right _ _)) ((hq.of_dvd_right (dvd_mul_left _ _)).of_dvd_left d.hq)
    d.hd d.b₀ d.f d.k d.m
  let D := univ.filter fun x : Digits T => G (readDigits T x)
  let D' := univ.filter fun r : Pattern a b => g r.1 r.2 ∈ D
  have he : (d.P.filter fun p => G (d.input p)) =
      d.P.filter fun p => pattern a b d.k d.m p ∈ D' := by
    ext p
    simp only [mem_filter, D', D, mem_univ, true_and]
    exact and_congr_right fun h => hloc _ _ fun i hi =>
      hg p (hP p h).2.2.1 (hP p h).2.2.2 (d.hk p h).2 i hi (hel i hi).2.2
  rw [he]
  refine (transfer_major hrect d.hR hA d.hξ d.hξ' d.hn hL hP
    (fun p h => (d.hP p h).2.2) d.k d.m d.hk d.hK d.hsize D').trans ?_
  rw [show ((D'.card : ℝ) / Fintype.card (Pattern a b)) =
    mean T (fun x => if G x then 1 else 0) from (event_fraction g D).trans (mean_digits T G)]
  apply add_le_add le_rfl
  have hm : (Fintype.card (Pattern a b) : ℝ) ≤ M ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hprod 2)
    rw [card_pattern, ← Nat.cast_pow]
    apply Nat.cast_le.mpr
    calc
      _ ≤ a * a * b * b := by gcongr <;> exact Nat.totient_le _
      _ = _ := by ring
  have hn := d.n_pos
  have hr := zero_lt_one.trans d.hR
  unfold error
  gcongr

end Bin
end PrimeCover.LargeModulus
