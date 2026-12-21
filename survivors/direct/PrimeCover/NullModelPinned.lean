/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelSecond

@[expose] public section

/-! # Positive moments at a pin

The estimates are recorded before applying Markov's inequality. They
remain useful for a different sampling law when only raw moments can
be transferred. The pin is exposed with no averaging required.
-/

open Finset Filter
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel
open scoped Classical
open SieveTree LargeModulus

variable {E S A : Finset ℕ} {w ε v : ℝ} {N h m : ℕ} {F : Finset (Finset ℕ)}

theorem pinned_fixed_raw (hw : 1 ≤ w)
    (hE : ∀ i ∈ E, w < (i : ℝ)) (hp : ∀ i ∈ E, i.Prime)
    (hS : S ⊆ E) (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (henv : ∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * w ^ ((U.card : ℝ) / 4))
    (b : ℕ → ℕ) (h : ℕ) :
    (∑ x ∈ worlds E, density E w x *
      (∑ U ∈ remaining F S, count E w (hits (range N) b S) U x)^h) ≤
    ((2 * N * w ^ ((S.card:ℝ) / 4) / modulusProd S) *
      (2 ^ (h * m) * ∏ i ∈ E \ S, (1 + 1 / (i:ℝ)))) ^ h := by
  let C := hits (range N) b S
  have hA : C ⊆ range N := filter_subset _ _
  have hcong : ∀ u ∈ C, ∀ v ∈ C, ∀ i ∈ S, u ≡ v [MOD i] := by
    intro u hu v hv i hi
    exact ((mem_filter.mp hu).2 i hi).symm.trans ((mem_filter.mp hv).2 i hi)
  have hsub (U) (hU : U ∈ remaining F S) : U ⊆ E \ S := by
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hU
    exact sdiff_subset_sdiff (hF T (mem_filter.mp ht).1) (Subset.refl S)
  have hcard (U) (hU : U ∈ remaining F S) : U.card ≤ m := by
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hU
    exact (card_le_card sdiff_subset).trans (hm T (mem_filter.mp ht).1)
  have hpr : ∀ i ∈ S ∪ (E \ S), i.Prime := fun i hi =>
    hp i (union_subset hS sdiff_subset hi)
  refine pinned_raw_moment (obs := obs E) hw (Nat.cast_nonneg N) disjoint_sdiff_self_right
    (fun i hi => Nat.cast_pos.mpr (hpr i hi).pos)
    (fun x _ => density_nonneg hw hE x) (density_total hw hE) hsub hcard
    (fun T hT x _ => count_nonneg hw hE ((hsub T hT).trans sdiff_subset) C x)
    (fun T _ => count_reads E w C T) ?_ ?_
  · intro T hT U hu
    obtain ⟨V, hv, rfl⟩ := mem_image.mp hT
    obtain ⟨hv, hs⟩ := mem_filter.mp hv
    exact henv V hv _ (union_subset hs (hu.trans sdiff_subset))
  · intro W _ _ Z hZ hz T hT
    have hP : ∀ i ∈ S ∪ (T ∩ W), i.Prime := fun i hi =>
      hpr i (union_subset_union (Subset.refl _) (inter_subset_left.trans (hsub T hT)) hi)
    exact count_step_of_fresh (S := S) (U := T ∩ W) (V := T \ W)
      (C := candidates E C (T ∩ W)) (X := score E w (T \ W)) (R := count E w C T)
      hw (fun x _ => density_nonneg hw hE x) hZ hz
      (fun _ _ => (filter_subset _ _).trans hA) (candidates_reads E C inter_subset_right)
      (fun x _ _ hu _ hv => candidates_modEq hP hcong x hu hv)
      (fun x _ => (count_restriction E T C W w x).le)
      (fun j _ _ _ hobs => fresh_mean hw hE (sdiff_subset.trans
        ((hsub T hT).trans sdiff_subset)) sdiff_disjoint j hobs)

theorem pin_raw (hw : 1 ≤ w)
    (hE : ∀ i ∈ E, w < (i : ℝ)) (hp : ∀ i ∈ E, i.Prime)
    (hS : S ⊆ E) (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (henv : ∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * w ^ ((U.card : ℝ) / 4))
    (h : ℕ) :
    (∑ I ∈ E.powerset, mass E (sampleRate w) I * mean E
      (fun b => (pinValue S N F w I b)^h)) ≤
    ((2 * N * w ^ ((S.card:ℝ) / 4) / modulusProd S) *
      (2 ^ (h * m) * ∏ i ∈ E \ S, (1 + 1 / (i:ℝ)))) ^ h := by
  rw [average_function]
  let G := fun x => (pinValue S N F w (picked E x) (reps E x))^h
  refine mix_bound hw hE S G ?_
  intro y _
  refine le_trans ?_ (pinned_fixed_raw hw hE hp hS hF hm henv (reps E y) h)
  refine sum_le_sum fun x _ => ?_
  let z : State E := fun i => if i.val ∈ S then y i else x i
  have hxy : ∀ i ∈ E \ S, obs E i x = obs E i z := by
    intro i hi
    obtain ⟨he, hn⟩ := mem_sdiff.mp hi
    simp [obs, z, he, hn]
  have hhit : hits (range N) (reps E z) S = hits (range N) (reps E y) S := by
    ext j
    simp only [hits, mem_filter]
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
    simp [reps, obs, z, hS hi, hi]
  change density E w x * G z ≤ _
  unfold G pinValue
  rw [estimator_eq hF S _ w x z hxy, hhit]

def pinLevel (N : ℕ) (S : Finset ℕ) (z ε : ℝ) :=
  ε / 4 * (N * V₀ z) * ∏ i ∈ S, pinWeight (PrimeCover.w z) i

theorem pinLevel_pos {z : ℝ} (hw : 1 ≤ PrimeCover.w z) (hε : 0 < ε) (hN : 0 < N)
    (hp : ∀ i ∈ S, i.Prime) : 0 < pinLevel N S z ε := by
  have hw₀ := zero_lt_one.trans_le hw
  have hv := V₀_pos z
  have hs := modulus_pos hp
  unfold pinLevel
  rw [prod_pinWeight hw₀.le, ← modulusProd]
  positivity

theorem pin_relative {z : ℝ} (hw : 1 ≤ PrimeCover.w z) (hε : 0 < ε) (hN : 0 < N)
    (hE : ∀ i ∈ E, PrimeCover.w z < (i : ℝ)) (hp : ∀ i ∈ E, i.Prime)
    (hS : S ⊆ E) (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (henv : ∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * PrimeCover.w z ^ ((U.card : ℝ) / 4))
    (h : ℕ) :
    (∑ I ∈ E.powerset, mass E (sampleRate (PrimeCover.w z)) I * mean E
      (fun b => (pinValue S N F (PrimeCover.w z) I b)^h)) / (pinLevel N S z ε)^h ≤
    (8 * (2 ^ (h * m) * ∏ i ∈ E \ S, (1 + 1 / (i:ℝ))) / (ε * V₀ z) *
        PrimeCover.w z ^ (-(S.card:ℝ) / 4)) ^ h := by
  have hw₀ := zero_lt_one.trans_le hw
  have hv := V₀_pos z
  have hpS : ∀ i ∈ S, i.Prime := fun i hi => hp i (hS hi)
  have hs := modulus_pos hpS
  have hl := pinLevel_pos hw hε hN hpS
  refine (div_le_div_of_nonneg_right (pin_raw hw hE hp hS hF hm henv h)
    (pow_nonneg hl.le _)).trans_eq ?_
  rw [← div_pow]
  congr 1
  unfold pinLevel
  rw [prod_pinWeight hw₀.le, ← modulusProd, show -(S.card:ℝ)/4 = (S.card:ℝ)/4 -
    (S.card:ℝ)/2 by ring, Real.rpow_sub hw₀]
  field_simp
  ring

theorem pin_moment (K M : ℕ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ {E S : Finset ℕ} {N : ℕ} {F : Finset (Finset ℕ)},
    0 < N →
    (∀ i ∈ E, i.Prime ∧ PrimeCover.w z < (i : ℝ) ∧ (i : ℝ) ≤ PrimeCover.w z ^ (K + 1)) →
    S ⊆ E → S ≠ ∅ → (∀ T ∈ F, T ⊆ E) → (∀ T ∈ F, T.card ≤ K+1) →
    (∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * PrimeCover.w z ^ ((U.card : ℝ) / 4)) →
    (∑ I ∈ E.powerset, mass E (sampleRate (PrimeCover.w z)) I * mean E
      (fun b => (pinValue S N F (PrimeCover.w z) I b)^(16*M))) /
        (pinLevel N S z ε)^(16*M) ≤ 1 / PrimeCover.w z ^ M := by
  obtain ⟨C,hc,hC⟩ := product_bound K
  let h := 16*M
  let D := 8 * (2 ^ (h * (K+1)) * C) / ε
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp tendsto_w_atTop
  filter_upwards [hC, tendsto_w_atTop.eventually (eventually_gt_atTop 1),
    eventually_factor, ht.eventually (eventually_ge_atTop D)] with z hprod hw hv hD
  intro E S N F hN hE hS hne hF hm henv
  let X := PrimeCover.w z
  have hx := zero_lt_one.trans hw
  have hv₀ := V₀_pos z
  have hconstant : 8 * (2 ^ (h * (K+1)) * ∏ i ∈ E \ S, (1 + 1/(i:ℝ))) / ε ≤
      X ^ (1/16:ℝ) := by
    refine le_trans ?_ hD
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hprod _ (fun i hi => hE i (sdiff_subset hi)))
        (by positivity)) (by positivity)) hε.le
  have hs : X ^ (-(S.card:ℝ)/4) ≤ X ^ (-(1:ℝ)/4) := by
    have hcard : (1:ℝ) ≤ S.card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    exact Real.rpow_le_rpow_of_exponent_le hw.le (by linarith)
  have htarget : (X ^ (1/16:ℝ) / (1 / X ^ (1/8:ℝ)) * X ^ (-(1:ℝ)/4))^h =
      1 / X ^ M := by
    have hx₀ : 0 < X := hx
    rw [one_div (X ^ (1/8:ℝ)), div_inv_eq_mul, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀,
      ← Real.rpow_mul_natCast hx₀.le, one_div (X^M), ← Real.rpow_natCast X M,
      ← Real.rpow_neg hx₀.le]
    unfold h
    push_cast
    congr 1
    ring
  refine (pin_relative hw.le hε hN (fun i hi => (hE i hi).2.1)
    (fun i hi => (hE i hi).1) hS hF hm henv h).trans ?_
  refine le_trans ?_ htarget.le
  rw [← div_div]
  have hx₀ : 0 < X := hx
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul
    (div_le_div₀ (by positivity) hconstant (by positivity) hv) hs
      (by positivity) (by positivity)) h

end NullModel

end PrimeCover.Sampling
