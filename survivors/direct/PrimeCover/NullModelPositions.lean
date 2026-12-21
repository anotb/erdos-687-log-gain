/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelSift
public import PrimeCover.LargeModulusLaw

@[expose] public section

/-! # Zero-based small-prime concentration for the sample comparison

Translate both the interval and the residue assignments by one. The
translation is injective on canonical assignments, so an exceptional
set in zero-based coordinates is bounded by its one-based counterpart.
-/

open Finset Filter
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel
open scoped Classical
open SieveTree LargeModulus

variable {B : Finset ℕ} {x : Assignment B}

def shift (B : Finset ℕ) (a : Assignment B) : Assignment B :=
  fun p => (a p + 1) % p.val

theorem shift_mem (hp : ∀ p ∈ B, p.Prime) (x : Assignment B) :
    shift B x ∈ draws B :=
  Fintype.mem_piFinset.mpr fun p =>
    mem_range.mpr (Nat.mod_lt _ (hp _ p.property).pos)

theorem shift_inj {a b : Assignment B} (ha : a ∈ draws B) (hb : b ∈ draws B)
    (h : shift B a = shift B b) : a = b := by
  funext p
  have heq : a p ≡ b p [MOD p.val] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (congrFun h p)
  unfold Nat.ModEq at heq
  rwa [Nat.mod_eq_of_lt (mem_range.mp (Fintype.mem_piFinset.mp ha p)),
    Nat.mod_eq_of_lt (mem_range.mp (Fintype.mem_piFinset.mp hb p))] at heq

theorem shift_card (hx : x ∈ draws B) (N : ℕ) :
    (positions B N (extend B x)).card = (sift B N (extend B (shift B x))).card := by
  have heq (j i : ℕ) (hi : i ∈ B) :
      extend B x i ≠ j % i ↔ ¬ j+1 ≡ extend B (shift B x) i [MOD i] := by
    simp only [extend, dite_eq_left hi, shift]
    let p : B := ⟨i,hi⟩
    have hx' : x p < i := mem_range.mp (Fintype.mem_piFinset.mp hx p)
    have hmod := Nat.mod_modEq (x p + 1) i
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · have h' : j ≡ x p [MOD i] := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hx']
        exact h.symm
      exact (h'.add_right 1).trans hmod.symm
    · have h' : j ≡ x p [MOD i] := Nat.ModEq.add_right_cancel
        (Nat.ModEq.refl 1) (h.trans hmod)
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx'] at h'
      exact h'.symm
  refine card_bij' (fun j _ => j+1) (fun j _ => j-1) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨h, hp⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.le_add_left _ _, mem_range.mp h⟩,
      fun i hi => (heq j i hi).mp (hp i hi)⟩
  · intro j hj
    obtain ⟨h, hp⟩ := mem_filter.mp hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), fun i hi => (heq (j-1) i hi).mpr ?_⟩
    rw [Nat.sub_add_cancel h1]
    exact hp i hi
  · intro j _
    exact Nat.add_sub_cancel j 1
  · intro j hj
    exact Nat.sub_add_cancel (mem_Icc.mp (mem_filter.mp hj).1).1

theorem positions_power (hs : Interior.InputSieve) {η : ℝ} (hη : 0 < η) (M : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ N : ℕ, w z ≤ N →
    ((draws (small (w z))).filter fun x => η * (N * V₀ z) <
      |((positions (small (w z)) N (extend (small (w z)) x)).card : ℝ) - N * V₀ z|).card /
      modulusProd (small (w z)) ≤ 1 / w z ^ M := by
  filter_upwards [tendsto_w_atTop.eventually (sift_power hs hη M)] with z hz
  intro N hN
  have hp : ∀ i ∈ small (w z), i.Prime := fun _ hi => (mem_filter.mp hi).2
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (modulus_pos hp).le)
    (hz N hN)
  refine card_le_card_of_injOn (shift _) ?_ ?_
  · intro x hx
    obtain ⟨h,ht⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨shift_mem hp x, ?_⟩
    rw [shift_card h N] at ht
    exact ht
  · intro a ha b hb
    exact shift_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1

theorem eventual_positions (hs : Interior.InputSieve) (K M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ {E : Finset ℕ} {F : Finset (Finset ℕ)} {N : ℕ},
    w z ≤ N →
    (∀ i ∈ E, i.Prime ∧ w z < (i : ℝ) ∧ (i : ℝ) ≤ w z ^ (K + 1)) →
    (∀ T ∈ F, T ⊆ E) →
    ((draws (small (w z))).filter fun x => ε / 4 * (N * V₀ z) <
      |(((positions (small (w z)) N (extend (small (w z)) x)).card : ℝ) - N * V₀ z)
        * reciprocalSum F|).card / modulusProd (small (w z)) ≤ 1 / w z ^ M := by
  obtain ⟨C, hc, hC⟩ := product_bound K
  let η := ε / 4 / C
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [positions_power hs hη M, hC] with z hz hzc
  intro E F N hN hE hF
  have hp : ∀ i ∈ small (w z), i.Prime := fun _ hi => (mem_filter.mp hi).2
  have hR : 0 ≤ reciprocalSum F := sum_nonneg fun _ _ => by positivity
  have hle := (reciprocalSum_le hF).trans (hzc E hE)
  refine le_trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card ?_)) (modulus_pos hp).le) (hz N hN)
  intro x hx
  obtain ⟨hx',hx⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx',?_⟩
  rw [abs_mul, abs_of_nonneg hR] at hx
  by_contra! h
  have hg := mul_le_mul h hle hR ((abs_nonneg _).trans h)
  have heq : η * (N * V₀ z) * C = ε / 4 * (N * V₀ z) := by unfold η; field_simp
  exact (not_lt_of_ge (hg.trans_eq heq)) hx

end NullModel

end PrimeCover.Sampling
