/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModel
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

/-! # Uniform comparison estimates on an arbitrary fixed set of survivors

The interval is indexed from zero. The subset A records the coordinates
surviving small primes or the coordinates in prescribed classes at the
pins. Every other class and sampling indicator is drawn independently.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel

variable {E S U T A W : Finset ℕ} {w : ℝ} {N h m : ℕ} {F : Finset (Finset ℕ)}

/-- A candidate must both hit the observed classes and have the
corresponding already exposed sample indicators equal to one. -/
def candidates (E A U : Finset ℕ) (x : State E) : Finset ℕ :=
  A.filter fun j => ∀ i ∈ U, obs E i x = (j % i, true)

theorem candidates_reads (E A : Finset ℕ) (hu : U ⊆ W) (x y : State E)
    (hxy : ∀ i ∈ W, obs E i x = obs E i y) :
    candidates E A U x = candidates E A U y := by
  ext j
  simp only [candidates, mem_filter]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by
    rw [hxy i (hu hi)]

theorem score_eq_ite (E T : Finset ℕ) (w : ℝ) (j : ℕ) (x : State E) :
    score E w T j x =
      if ∀ i ∈ T, obs E i x = (j % i, true)
      then (∏ i ∈ T, sampleRate w i)⁻¹ else 0 := by
  split
  next ha =>
    rw [score, ← prod_inv_distrib]
    exact prod_congr rfl fun i hi => by simp [pulse, ha i hi]
  next ha =>
    push Not at ha
    obtain ⟨i, hi, hne⟩ := ha
    refine prod_eq_zero hi ?_
    have he : ¬ ((obs E i x).1 = j % i ∧ (obs E i x).2 = true) :=
      fun h => hne (Prod.ext h.1 h.2)
    exact ite_eq_right he

theorem count_restriction (E T A W : Finset ℕ) (w : ℝ) (x : State E) :
    count E w A T x =
      (∑ j ∈ candidates E A (T ∩ W) x, score E w (T \ W) j x) /
        (∏ i ∈ T ∩ W, sampleRate w i) := by
  unfold candidates count
  rw [sum_filter, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hs : score E w T j x = score E w (T \ W) j x * score E w (T ∩ W) j x := by
    unfold score
    rw [← prod_union (disjoint_sdiff_inter T W), sdiff_union_inter]
  rw [hs, score_eq_ite E (T ∩ W)]
  split <;> simp

/-- The elementary CRT implication, including the empty product. -/
theorem modEq_prod {u v : ℕ} (hU : ∀ i ∈ U, i.Prime)
    (hu : ∀ i ∈ U, u ≡ v [MOD i]) : u ≡ v [MOD ∏ i ∈ U, i] := by
  induction U using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert i U hi ih =>
    rw [prod_insert hi]
    have hprime := hU i (mem_insert_self _ _)
    have hc : i.Coprime (∏ j ∈ U, j) := by
      refine Nat.coprime_prod_right_iff.mpr fun j hj => ?_
      exact (Nat.coprime_primes hprime (hU j (mem_insert_of_mem hj))).mpr
        (fun h => hi (h.symm ▸ hj))
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨hu i (mem_insert_self _ _), ih (fun j hj => hU j (mem_insert_of_mem hj))
      (fun j hj => hu j (mem_insert_of_mem hj))⟩

theorem candidates_modEq (hP : ∀ i ∈ S ∪ U, i.Prime)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ∀ i ∈ S, u ≡ v [MOD i])
    (x : State E) {u v : ℕ} (hu : u ∈ candidates E A U x) (hv : v ∈ candidates E A U x) :
    u ≡ v [MOD ∏ i ∈ S ∪ U, i] := by
  obtain ⟨hua, huobs⟩ := mem_filter.mp hu
  obtain ⟨hva, hvobs⟩ := mem_filter.mp hv
  refine modEq_prod hP fun i hi => ?_
  rcases mem_union.mp hi with h | h
  · exact hA u hua v hva i h
  · exact congrArg Prod.fst ((huobs i h).symm.trans (hvobs i h))

theorem count_le (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ))
    (hT : T ⊆ E) (hP : ∀ i ∈ T, i.Prime)
    (hA : A ⊆ range N)
    {Z : State E → ℝ} (hZ : ∀ x ∈ worlds E, 0 ≤ Z x) (hread : readsOnly (obs E) W Z) :
    (∑ x ∈ worlds E, density E w x * Z x * count E w A T x) ≤
      ((1 + N / modulusProd (T ∩ W)) / (∏ i ∈ T ∩ W, sampleRate w i)) *
        (1 / modulusProd (T \ W)) * ∑ x ∈ worlds E, density E w x * Z x := by
  have hp : ∀ i ∈ ∅ ∪ (T ∩ W), i.Prime := fun i hi =>
    hP i (inter_subset_left (by simpa using hi : i ∈ T ∩ W))
  have hh := count_step_of_fresh (S := ∅) (U := T ∩ W) (V := T \ W)
    (C := candidates E A (T ∩ W)) (X := score E w (T \ W)) (R := count E w A T)
    hw (fun x _ => density_nonneg hw hE x) hZ hread
    (fun _ _ => (filter_subset _ _).trans hA)
    (candidates_reads E A inter_subset_right)
    (fun x _ _ hu _ hv => candidates_modEq hp (by simp) x hu hv)
    (fun x _ => (count_restriction E T A W w x).le)
    (fun j _ _ _ hobs => fresh_mean hw hE (sdiff_subset.trans hT)
      sdiff_disjoint j hobs)
  simpa only [empty_union] using hh

/-- The centred comparison moment. It is uniform over every fixed
subset A of the interval, including A empty. -/
theorem centered (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ))
    (hp : ∀ i ∈ E, i.Prime) (hA : A ⊆ range N)
    (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (henv : ∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * w ^ ((U.card : ℝ) / 4))
    (heven : Even h) :
    (∑ x ∈ worlds E, density E w x *
      |(∑ T ∈ F, count E w A T x) - A.card * reciprocalSum F| ^ h) ≤
      (3 * N * (2 ^ (h * m) * ∏ i ∈ E, (1 + 1 / (i : ℝ))) / w ^ (1 / 4 : ℝ)) ^ h := by
  have hn : A.card ≤ N := (card_le_card hA).trans (card_range N).le
  exact centered_moment_of_count (obs := obs E) hw (Nat.cast_nonneg _)
    (Nat.cast_le.mpr hn) heven hE (fun x _ => density_nonneg hw hE x)
    (density_total hw hE) hF hm
    (fun T hT x _ => count_nonneg hw hE (hF T hT) A x)
    (fun T _ => count_reads E w A T)
    henv (fun _ _ _ T hT hd _ hZ => count_mean hw hE (hF T hT) hd A hZ)
    (fun _ _ _ _ hZ hread T hT => count_le hw hE (hF T hT)
      (fun i hi => hp i (hF T hT hi)) hA hZ hread)

/-- The positive pinned test, conditional on arbitrary fixed residues at S.
A is contained in the corresponding progression. Here F consists of the
remaining sets after removing S. Only the fresh classes are random. -/
theorem pinned_tail {ε v : ℝ}
    (hw : 1 ≤ w) (hN : 0 < N) (hv : 0 < v) (hε : 0 < ε)
    (hd : Disjoint S E) (hp : ∀ i ∈ S ∪ E, i.Prime)
    (hE : ∀ i ∈ E, w < (i : ℝ))
    (hA : A ⊆ range N) (hcong : ∀ u ∈ A, ∀ v ∈ A, ∀ i ∈ S, u ≡ v [MOD i])
    (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (henv : ∀ T ∈ F, ∀ U ⊆ T, modulusProd (S ∪ U) ≤ N * w ^ (((S ∪ U).card : ℝ) / 4))
    (h : ℕ) :
    (∑ x ∈ worlds E with ε / 4 * (N * v) * (∏ i ∈ S, pinWeight w i) <
        (∑ T ∈ F, count E w A T x), density E w x) ≤
      (8 * (2 ^ (h * m) * ∏ i ∈ E, (1 + 1 / (i : ℝ))) / (ε * v) *
        w ^ (-(S.card : ℝ) / 4)) ^ h := by
  refine pinned_tail_of_fresh (obs := obs E) hw hN hv hε hd
    (fun i hi => Nat.cast_pos.mpr (hp i hi).pos)
    (fun x _ => density_nonneg hw hE x) (density_total hw hE) hF hm
    (fun T hT x _ => count_nonneg hw hE (hF T hT) A x)
    (fun T _ => count_reads E w A T) henv ?_
  intro W _ _ T hT
  have hP : ∀ i ∈ S ∪ (T ∩ W), i.Prime := fun i hi =>
    hp i (union_subset_union (Subset.refl _) (inter_subset_left.trans (hF T hT)) hi)
  exact ⟨candidates E A (T ∩ W), score E w (T \ W),
    (fun _ _ => (filter_subset _ _).trans hA), candidates_reads E A inter_subset_right,
    (fun x _ _ hu _ hv => candidates_modEq hP hcong x hu hv),
    (fun x _ => (count_restriction E T A W w x).le),
    (fun j _ _ _ hobs => fresh_mean hw hE (sdiff_subset.trans (hF T hT))
      sdiff_disjoint j hobs)⟩

/-- Basic unpinned tail when the fixed small-prime count is close to
its nominal value. This estimate does not require the sample to be valid. -/
theorem basic_tail {ε v : ℝ}
    (hw : 1 ≤ w) (hN : 0 < N) (hv : 0 < v) (hε : 0 < ε)
    (hE : ∀ i ∈ E, w < (i : ℝ)) (hp : ∀ i ∈ E, i.Prime)
    (hA : A ⊆ range N) (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (henv : ∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * w ^ ((U.card : ℝ) / 4))
    (heven : Even h)
    (hsmall : |((A.card : ℝ) - N * v) * reciprocalSum F| ≤ ε / 4 * (N * v)) :
    (∑ x ∈ worlds E with ε * (N * v) / 2 <
      |(∑ T ∈ F, count E w A T x) - (N * v) * reciprocalSum F|, density E w x) ≤
      (12 * (2 ^ (h * m) * ∏ i ∈ E, (1 + 1 / (i : ℝ))) /
        (ε * v * w ^ (1 / 4 : ℝ))) ^ h := by
  let t := ε / 4 * (N * v)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have ht : 0 < t := by unfold t; positivity
  let L := 3 * N * (2 ^ (h * m) * ∏ i ∈ E, (1 + 1 / (i : ℝ))) / w ^ (1 / 4 : ℝ)
  have hmom := centered hw hE hp hA hF hm henv heven
  calc
    _ ≤ (L / t) ^ h := by
      rw [div_pow, le_div_iff₀ (pow_pos ht _), sum_filter, sum_mul]
      refine le_trans (sum_le_sum fun x _ => ?_) hmom
      have hd := density_nonneg hw hE x
      split
      next hx =>
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ?_ _) hd
        have hi := abs_sub_le (∑ T ∈ F, count E w A T x) (A.card * reciprocalSum F)
          (N * v * reciprocalSum F)
        rw [sub_mul] at hsmall
        unfold t
        linarith only [hi, hsmall, hx]
      next =>
        rw [zero_mul]
        exact mul_nonneg hd (pow_nonneg (abs_nonneg _) _)
    _ = _ := by
      have hw₀ := zero_lt_one.trans_le hw
      unfold L t
      congr 1
      field_simp
      ring

end NullModel

end PrimeCover.Sampling
