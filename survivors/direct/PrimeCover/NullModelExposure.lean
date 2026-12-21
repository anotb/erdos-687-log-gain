/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelMarks

@[expose] public section

/-! # Exposure martingale for the small-prime sift

Under the uniform law expose an arbitrary subset of primes. The observed
survivor count multiplied by the product of the pending local densities
has a centered increment against every function of the exposed residues.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel
open scoped Classical

variable {E W S : Finset ℕ} {i N : ℕ}

def hit (i j : ℕ) (a : Atom) : ℝ := if j ≡ a.1 [MOD i] then 1 else 0

theorem localMass_hit (hi : 0 < i) (j : ℕ) :
    (∑ a ∈ atoms i, localMass 1 i a * hit i j a) = 1 / (i : ℝ) := by
  have hmod : j % i ∈ range i := mem_range.mpr (Nat.mod_lt _ hi)
  rw [atoms, sum_product]
  calc
    _ = ∑ r ∈ range i, if j % i = r then 1 / (i : ℝ) else 0 := by
      refine sum_congr rfl fun r hr => ?_
      simp only [Fintype.sum_bool, localMass, hit, ite_true, Bool.false_eq_true,
        ite_false, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hr)]
      split <;> ring
    _ = _ := by rw [sum_ite_eq, ite_eq_left hmod]

theorem hit_mean (hE : ∀ k ∈ E, 1 < (k : ℝ)) (hi : i ∈ E) (j : ℕ) :
    ∑ x ∈ worlds E, density E 1 x * hit i j (obs E i x) = 1 / (i : ℝ) := by
  let g (k : E) (a : Atom) := if k.val = i then hit i j a else 1
  have hpos (k : E) : 0 < k.val := by
    exact_mod_cast (zero_lt_one.trans (hE k k.property))
  have hg (x : State E) : hit i j (obs E i x) = ∏ k : E, g k (x k) := by
    rw [prod_eq_single ⟨i, hi⟩]
    · simp [obs, hi, g]
    · intro k _ hk
      exact ite_eq_right fun heq => hk (Subtype.ext heq)
    · simp
  simp_rw [hg, density, ← prod_mul_distrib]
  unfold worlds
  rw [← prod_univ_sum (fun k : E => atoms k.val)
    (fun k a => localMass 1 k.val a * g k a)]
  rw [prod_eq_single ⟨i, hi⟩]
  · simpa [g] using localMass_hit (hpos ⟨i, hi⟩) j
  · intro k _ hk
    have hn : k.val ≠ i := fun heq => hk (Subtype.ext heq)
    simpa [g, hn] using localMass_total 1 (hpos k)
  · simp

def sift (W : Finset ℕ) (N : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun j => ∀ k ∈ W, ¬ j ≡ a k [MOD k]

def removed (W : Finset ℕ) (N i : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (sift W N a).filter fun j => j ≡ a i [MOD i]

def loaded (E W : Finset ℕ) (N : ℕ) (x : State E) : ℝ :=
  (sift W N (reps E x)).card * ∏ k ∈ E \ W, (1 - 1/(k:ℝ))

theorem sift_agree {x y : State E} (N : ℕ)
    (hxy : ∀ i ∈ W, obs E i x = obs E i y) :
    sift W N (reps E x) = sift W N (reps E y) := by
  unfold sift
  refine filter_congr fun j _ => ?_
  exact forall_congr' fun i => forall_congr' fun hi => by rw [reps, hxy i hi, reps]

theorem loaded_reads (E W : Finset ℕ) (N : ℕ) :
    readsOnly (obs E) W (loaded E W N) := by
  intro x y hxy
  rw [loaded, loaded, sift_agree N hxy]

theorem removed_mean (hE : ∀ k ∈ E, 1 < (k : ℝ)) (hi : i ∈ E) (hf : i ∉ W)
    (N : ℕ) {Z : State E → ℝ} (hZ : readsOnly (obs E) W Z) :
    (∑ x ∈ worlds E, density E 1 x * Z x * (removed W N i (reps E x)).card) =
      (∑ x ∈ worlds E, density E 1 x * Z x * (sift W N (reps E x)).card) / (i:ℝ) := by
  let Y := fun j x => if j ∈ sift W N (reps E x) then Z x else 0
  have hY (j) : readsOnly (obs E) W (Y j) := by
    intro x y hxy
    unfold Y
    rw [sift_agree N hxy, hZ x y hxy]
  have hX (j) : readsOnly (obs E) {i} (fun x => hit i j (obs E i x)) := by
    intro x y hxy
    exact congrArg _ (hxy i (mem_singleton_self _))
  have heq (j) : (∑ x ∈ worlds E, density E 1 x * Y j x * hit i j (obs E i x)) =
      (∑ x ∈ worlds E, density E 1 x * Y j x) / (i:ℝ) := by
    rw [disjoint_mean le_rfl hE (hY j) (hX j) (disjoint_singleton_left.mpr hf),
      hit_mean hE hi, one_div, ← div_eq_mul_inv]
  have hsub (x : State E) : Icc 1 N ∩ sift W N (reps E x) = sift W N (reps E x) :=
    inter_eq_right.mpr (filter_subset _ _)
  calc
    _ = ∑ j ∈ Icc 1 N, ∑ x ∈ worlds E,
        density E 1 x * Y j x * hit i j (obs E i x) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have hh (j) : density E 1 x * Y j x * hit i j (obs E i x) =
          if j ∈ sift W N (reps E x) then
            density E 1 x * Z x * hit i j (obs E i x) else 0 := by
        simp only [Y, mul_ite, ite_mul, zero_mul, mul_zero]
      simp_rw [hh]
      rw [sum_ite_mem, hsub, ← mul_sum, removed, natCast_card_filter]
      rfl
    _ = _ := by
      simp_rw [heq]
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul, sum_comm]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      simp only [Y, mul_ite, mul_zero, sum_ite_mem, hsub, sum_const, nsmul_eq_mul]
      ring

theorem loaded_change (hi : i ∈ E) (hf : i ∉ W) (N : ℕ) (x : State E) :
    loaded E (insert i W) N x - loaded E W N x =
      ((sift W N (reps E x)).card / (i:ℝ) - (removed W N i (reps E x)).card) *
        ∏ k ∈ E \ insert i W, (1 - 1 / (k:ℝ)) := by
  have hpart : (removed W N i (reps E x)).card + (sift (insert i W) N (reps E x)).card =
      (sift W N (reps E x)).card := by
    have heq : sift (insert i W) N (reps E x) =
        (sift W N (reps E x)).filter (fun j => ¬ j ≡ reps E x i [MOD i]) := by
      ext j
      simp [sift, and_assoc, and_left_comm, and_comm]
    rw [heq]
    exact card_filter_add_card_filter_not _
  have hc : ((sift (insert i W) N (reps E x)).card : ℝ) =
      (sift W N (reps E x)).card - (removed W N i (reps E x)).card := by
    rw [← hpart, Nat.cast_add]
    ring
  have hrest : E \ W = insert i (E \ insert i W) := by
    rw [sdiff_insert, insert_erase (mem_sdiff.mpr ⟨hi, hf⟩)]
  unfold loaded
  rw [hc, hrest, prod_insert (by simp)]
  ring

theorem loaded_centered (hE : ∀ k ∈ E, 1 < (k : ℝ)) (hi : i ∈ E) (hf : i ∉ W)
    (N : ℕ) {Z : State E → ℝ} (hZ : readsOnly (obs E) W Z) :
    ∑ x ∈ worlds E, density E 1 x * Z x *
      (loaded E (insert i W) N x - loaded E W N x) = 0 := by
  simp_rw [loaded_change hi hf, ← mul_assoc, ← sum_mul, mul_sub, sum_sub_distrib,
    removed_mean hE hi hf N hZ, div_eq_mul_inv, ← mul_assoc, ← sum_mul, sub_self, zero_mul]

theorem removed_cap (a : ℕ → ℕ) :
    ((removed W N i a).card : ℝ) ≤ 1 + (N:ℝ)/i := by
  let C := (range N).filter fun j => j + 1 ≡ a i [MOD i]
  have hc : (removed W N i a).card ≤ C.card := by
    refine card_le_card_of_injOn (fun j => j - 1) ?_ ?_
    · intro j hj
      obtain ⟨hj, hcong⟩ := mem_filter.mp hj
      obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp hj).1
      exact mem_filter.mpr ⟨mem_range.mpr (show j - 1 < N by omega), by rwa [Nat.sub_add_cancel h1]⟩
    · intro j hj k hk heq
      have h1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hj).1).1).1
      have h2 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hk).1).1).1
      dsimp at heq
      omega
  have hg : ∀ j ∈ C, ∀ k ∈ C, j ≡ k [MOD ∏ u ∈ ({i} : Finset ℕ), u] := by
    intro j hj k hk
    rw [prod_singleton]
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
  refine le_trans (Nat.cast_le.mpr hc) ?_
  simpa [modulusProd] using single_class_cap (filter_subset _ _) hg

theorem loaded_bound (hE : ∀ k ∈ E, 1 < (k : ℝ)) (hi : i ∈ E) (hf : i ∉ W)
    (hN : (i:ℝ) ≤ N) (x : State E) :
    |loaded E (insert i W) N x - loaded E W N x| ≤ 2 * N / (i:ℝ) := by
  have hi0 := zero_lt_one.trans (hE i hi)
  have hprod : |∏ k ∈ E \ insert i W, (1 - 1/(k:ℝ))| ≤ 1 := by
    have hg (k) (hk : k ∈ E \ insert i W) : 0 ≤ 1 - 1/(k:ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one (hE k
        (mem_sdiff.mp hk).1).le |>.trans (by simp))
    rw [abs_of_nonneg (prod_nonneg hg)]
    exact (prod_le_prod₀ hg (fun k _ => sub_le_self 1
      (show 0 ≤ 1/(k:ℝ) by positivity))).trans (by simp)
  rw [loaded_change hi hf, abs_mul]
  refine (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)).trans ?_
  rw [mul_one]
  have hs : ((sift W N (reps E x)).card : ℝ) ≤ N := by
    exact_mod_cast (card_le_card (filter_subset _ _) : (sift W N (reps E x)).card ≤
      (Icc 1 N).card).trans (by simp)
  have hb := div_le_div_of_nonneg_right hs hi0.le
  have hc := removed_cap (W := W) (N := N) (i := i) (reps E x)
  have ha := (one_le_div hi0).mpr hN
  rw [mul_div_assoc]
  have h1 : 0 ≤ ((removed W N i (reps E x)).card : ℝ) := by positivity
  have h2 : 0 ≤ (sift W N (reps E x)).card / (i:ℝ) := by positivity
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end NullModel

end PrimeCover.Sampling
