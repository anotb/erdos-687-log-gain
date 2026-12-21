/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Detection

@[expose] public section

/-! # Pinned sampling moments after a partial exposure

The set `S` consists of pinned primes and `E` of the remaining primes.
The family `F` indexes the unpinned parts `T`. Each observation at `i`
includes the hit class and sample indicator. The finite conditional laws
below are expressed by testing against all nonnegative functions of the
observed data.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling

variable {w J : ℝ} {S U E W : Finset ℕ} {F : Finset (Finset ℕ)} {m h : ℕ}

/-- Product of the progression moduli, viewed as a real number. -/
def modulusProd (T : Finset ℕ) : ℝ := ∏ i ∈ T, (i : ℝ)

/-- The local envelope pays the cost of an already revealed overlap.
The factor involving U is retained for use in centred moments. -/
theorem sample_step (hw : 1 ≤ w) (hJ : 0 ≤ J) (hd : Disjoint S U)
    (hpos : ∀ i ∈ S ∪ U, 0 < (i : ℝ))
    (henv : modulusProd (S ∪ U) ≤ J * w ^ (((S ∪ U).card : ℝ) / 4)) :
    (1 + J / modulusProd (S ∪ U)) / (∏ i ∈ U, sampleRate w i) ≤
      (2 * J * w ^ ((S.card : ℝ) / 4) / modulusProd S) * w ^ (-(U.card : ℝ) / 2) := by
  have hw0 := zero_lt_one.trans_le hw
  have hs : 0 < modulusProd S := prod_pos fun i hi => hpos i (mem_union_left U hi)
  have hu : 0 < modulusProd U := prod_pos fun i hi => hpos i (mem_union_right S hi)
  have hprod : modulusProd (S ∪ U) = modulusProd S * modulusProd U := prod_union hd
  let a := ((S ∪ U).card : ℝ) / 4
  let b := 3 * (U.card : ℝ) / 4
  have ha : 1 ≤ w ^ a := Real.one_le_rpow hw (by positivity)
  have he : a - b = (S.card : ℝ) / 4 + (-(U.card : ℝ) / 2) := by
    unfold a b
    rw [card_union_of_disjoint hd, Nat.cast_add]
    ring
  calc
    _ = (modulusProd (S ∪ U) + J) / modulusProd S / w ^ b := by
      rw [prod_sampleRate hw0.le, hprod]
      change (1 + J / (modulusProd S * modulusProd U)) / (w ^ b / modulusProd U) = _
      field_simp
    _ ≤ (2 * J * w ^ a) / modulusProd S / w ^ b := by
      refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hs.le)
        (Real.rpow_nonneg hw0.le _)
      have h1 : J ≤ J * w ^ a := le_mul_of_one_le_right hJ ha
      change modulusProd (S ∪ U) ≤ J * w ^ a at henv
      linarith only [henv, h1]
    _ = _ := by
      have heq : w ^ a / w ^ b = w ^ ((S.card : ℝ) / 4) * w ^ (-(U.card : ℝ) / 2) := by
        rw [← Real.rpow_sub hw0, he, Real.rpow_add hw0]
      calc
        _ = (2 * J / modulusProd S) * (w ^ a / w ^ b) := by ring
        _ = _ := by
          rw [heq]
          ring

/-- Finite counterpart of summing the fresh reciprocal products over
all possible overlaps. This inequality is uniform in the family. -/
theorem fresh_sum_le (hF : ∀ T ∈ F, T ⊆ E) (hW : W.card ≤ h * m) :
    (∑ T ∈ F, 1 / modulusProd (T \ W)) ≤
      (2 : ℝ) ^ (h * m) * ∏ i ∈ E, (1 + 1 / (i : ℝ)) := by
  let e := fun T : Finset ℕ => (T ∩ W, T \ W)
  have hinj : Set.InjOn e (↑F : Set (Finset ℕ)) := by
    intro T _ V _ hv
    have hi : T ∩ W = V ∩ W := congrArg Prod.fst hv
    have hd : T \ W = V \ W := congrArg Prod.snd hv
    ext i
    by_cases h : i ∈ W
    · simpa [h] using (show i ∈ T ∩ W ↔ i ∈ V ∩ W by rw [hi])
    · simpa [h] using (show i ∈ T \ W ↔ i ∈ V \ W by rw [hd])
  calc
    _ ≤ ∑ p ∈ W.powerset ×ˢ E.powerset, 1 / modulusProd p.2 := by
      refine sum_le_sum_of_injOn e hinj ?_ (fun _ _ => le_rfl) ?_
      · intro p hp
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
          mem_powerset.mpr (sdiff_subset.trans (hF T hT))⟩
      · intro p _ _
        unfold modulusProd
        positivity
    _ = (2 : ℝ) ^ W.card * ∏ i ∈ E, (1 + 1 / (i : ℝ)) := by
      simp only [sum_product, sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat,
        prod_one_add]
      simp [modulusProd]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hW) (by positivity)

variable {Ω A : Type*} {B : Finset Ω} {p : Ω → ℝ} {obs : ℕ → Ω → A}
  {Y : Finset ℕ → Ω → ℝ}

/-- The function Z depends only on the observations in W. -/
def readsOnly (obs : ℕ → Ω → A) (W : Finset ℕ) (Z : Ω → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ W, obs i x = obs i y) → Z x = Z y

/-- The unpinned indices of a summand are T. The contribution is supported
on these indices. Conditional expectation bounds are stated by testing
against arbitrary nonnegative functions of the revealed coordinates. -/
theorem raw_moment_of_step {L : ℝ} (hL : 0 ≤ L) (hB : ∑ x ∈ B, p x = 1)
    (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (hY : ∀ T ∈ F, ∀ x ∈ B, 0 ≤ Y T x)
    (hobs : ∀ T ∈ F, readsOnly obs T (Y T))
    (hstep : ∀ W ⊆ E, W.card ≤ h * m → ∀ Z : Ω → ℝ, (∀ x ∈ B, 0 ≤ Z x) →
      readsOnly obs W Z →
        (∑ T ∈ F, ∑ x ∈ B, p x * Z x * Y T x) ≤ L * ∑ x ∈ B, p x * Z x) :
    (∑ x ∈ B, p x * (∑ T ∈ F, Y T x) ^ h) ≤ L ^ h := by
  have haux (n : ℕ) : ∀ W ⊆ E, W.card + n * m ≤ h * m →
      ∀ Z : Ω → ℝ, (∀ x ∈ B, 0 ≤ Z x) → readsOnly obs W Z →
      (∑ x ∈ B, p x * Z x * (∑ T ∈ F, Y T x) ^ n) ≤ L ^ n * ∑ x ∈ B, p x * Z x := by
    induction n with
    | zero => intros; simp
    | succ n ih =>
      intro W hW hsize Z hZ hread
      rw [Nat.succ_mul] at hsize
      calc
        _ = ∑ T ∈ F, ∑ x ∈ B,
            p x * (Z x * Y T x) * (∑ V ∈ F, Y V x) ^ n := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_mul, ← mul_sum, ← mul_sum, pow_succ]
          ring
        _ ≤ ∑ T ∈ F, L ^ n * ∑ x ∈ B, p x * (Z x * Y T x) := by
          refine sum_le_sum fun T hT => ih (W ∪ T) (union_subset hW (hF T hT)) ?_
            (fun x => Z x * Y T x) (fun x hx => mul_nonneg (hZ x hx) (hY T hT x hx)) ?_
          · have hcard := card_union_le W T
            have htm := hm T hT
            omega
          · intro x y hxy
            change Z x * Y T x = Z y * Y T y
            rw [hread x y (fun i hi => hxy i (mem_union_left T hi)),
              hobs T hT x y (fun i hi => hxy i (mem_union_right W hi))]
        _ ≤ L ^ n * (L * ∑ x ∈ B, p x * Z x) := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hL _)
          simpa only [mul_assoc] using hstep W hW (by omega) Z hZ hread
        _ = _ := by rw [pow_succ, mul_assoc]
  simpa only [mul_one, hB] using haux h ∅ (empty_subset E) (by simp)
    (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ => rfl)

/-- Pinned raw moments from the finite one-step counting inequality.
Each T in F is the set remaining after removal of S. The hypothesis hcount
is the one-step bound before using the local envelope. It records the CRT
count for the already fixed classes and the reciprocal weights for the
new classes. No uniformity in the classes at the pin is required. -/
theorem pinned_raw_moment (hw : 1 ≤ w) (hJ : 0 ≤ J)
    (hd : Disjoint S E) (hpos : ∀ i ∈ S ∪ E, 0 < (i : ℝ))
    (hp : ∀ x ∈ B, 0 ≤ p x) (hB : ∑ x ∈ B, p x = 1)
    (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (hY : ∀ T ∈ F, ∀ x ∈ B, 0 ≤ Y T x)
    (hobs : ∀ T ∈ F, readsOnly obs T (Y T))
    (henv : ∀ T ∈ F, ∀ U ⊆ T, modulusProd (S ∪ U) ≤ J * w ^ (((S ∪ U).card : ℝ) / 4))
    (hcount : ∀ W ⊆ E, W.card ≤ h * m → ∀ Z : Ω → ℝ, (∀ x ∈ B, 0 ≤ Z x) →
      readsOnly obs W Z → ∀ T ∈ F,
      (∑ x ∈ B, p x * Z x * Y T x) ≤
        ((1 + J / modulusProd (S ∪ (T ∩ W))) / (∏ i ∈ T ∩ W, sampleRate w i)) *
          (1 / modulusProd (T \ W)) * ∑ x ∈ B, p x * Z x) :
    (∑ x ∈ B, p x * (∑ T ∈ F, Y T x) ^ h) ≤
      ((2 * J * w ^ ((S.card : ℝ) / 4) / modulusProd S) *
        (2 ^ (h * m) * ∏ i ∈ E, (1 + 1 / (i : ℝ)))) ^ h := by
  have hw₀ := zero_lt_one.trans_le hw
  let L := 2 * J * w ^ ((S.card : ℝ) / 4) / modulusProd S
  have hL : 0 ≤ L := by
    unfold L modulusProd
    positivity
  refine raw_moment_of_step (mul_nonneg hL (by positivity)) hB hF hm hY hobs ?_
  intro W hW hcard Z hZ hreads
  have hz : 0 ≤ ∑ x ∈ B, p x * Z x :=
    sum_nonneg fun x hx => mul_nonneg (hp x hx) (hZ x hx)
  calc
    _ ≤ ∑ T ∈ F, L * (1 / modulusProd (T \ W)) * ∑ x ∈ B, p x * Z x := by
      refine sum_le_sum fun T hT => (hcount W hW hcard Z hZ hreads T hT).trans ?_
      have hu : T ∩ W ⊆ E := inter_subset_right.trans hW
      have hdis : Disjoint S (T ∩ W) :=
        Finset.disjoint_left.mpr fun i hi hU => Finset.disjoint_left.mp hd hi (hu hU)
      have hs := sample_step hw hJ hdis
        (fun i hi => hpos i (union_subset_union_right hu hi))
        (henv T hT (T ∩ W) inter_subset_left)
      apply mul_le_mul_of_nonneg_right _ hz
      refine mul_le_mul_of_nonneg_right ?_ (by unfold modulusProd; positivity)
      exact hs.trans (mul_le_of_le_one_right hL
        (Real.rpow_le_one_of_one_le_of_nonpos hw (by
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))))
    _ = (L * ∑ T ∈ F, 1 / modulusProd (T \ W)) * ∑ x ∈ B, p x * Z x := by
      rw [← sum_mul, ← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fresh_sum_le hF hcard) hL) hz

/-- The high positive moment implies the pinned test probability
bound. Here v is the small-prime survival factor and J*v is the mean. -/
theorem pinned_tail_of_raw {ε v : ℝ}
    (hw : 1 ≤ w) (hJ : 0 < J) (hv : 0 < v) (hε : 0 < ε)
    (hpos : ∀ i ∈ S, 0 < (i : ℝ)) (hp : ∀ x ∈ B, 0 ≤ p x)
    (hY : ∀ T ∈ F, ∀ x ∈ B, 0 ≤ Y T x)
    (hraw : (∑ x ∈ B, p x * (∑ T ∈ F, Y T x) ^ h) ≤
      ((2 * J * w ^ ((S.card : ℝ) / 4) / modulusProd S) *
        (2 ^ (h * m) * ∏ i ∈ E, (1 + 1 / (i : ℝ)))) ^ h) :
    (∑ x ∈ B with ε / 4 * (J * v) * (∏ i ∈ S, pinWeight w i) < (∑ T ∈ F, Y T x),
        p x) ≤
      (8 * (2 ^ (h * m) * ∏ i ∈ E, (1 + 1 / (i : ℝ))) / (ε * v) *
        w ^ (-(S.card : ℝ) / 4)) ^ h := by
  have hw0 := zero_lt_one.trans_le hw
  have hP : 0 < modulusProd S := prod_pos hpos
  let t := ε / 4 * (J * v) * (∏ i ∈ S, pinWeight w i)
  have ht' : t = ε / 4 * (J * v) * (w ^ ((S.card : ℝ) / 2) / modulusProd S) := by
    unfold t
    rw [prod_pinWeight hw0.le, modulusProd]
  have ht : 0 < t := by rw [ht']; positivity
  let L := 2 ^ (h * m) * ∏ i ∈ E, (1 + 1 / (i : ℝ))
  calc
    _ ≤ (((2 * J * w ^ ((S.card : ℝ) / 4) / modulusProd S) * L) / t) ^ h := by
      rw [div_pow, le_div_iff₀ (pow_pos ht h), sum_filter, sum_mul]
      refine le_trans (sum_le_sum fun x hx => ?_) hraw
      by_cases htx : t < ∑ T ∈ F, Y T x
      · rw [ite_eq_left htx]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htx.le h) (hp x hx)
      · rw [ite_eq_right htx, zero_mul]
        exact mul_nonneg (hp x hx) (pow_nonneg (sum_nonneg fun T hT => hY T hT x hx) _)
    _ = _ := by
      rw [ht', show -(S.card : ℝ) / 4 = (S.card : ℝ) / 4 - (S.card : ℝ) / 2 by ring,
        Real.rpow_sub hw0]
      unfold L
      congr 1
      field_simp
      ring

/-- All surviving coordinates in one progression occupy a single residue class. -/
theorem single_class_cap {C : Finset ℕ} {N : ℕ} (hC : C ⊆ range N)
    (hcong : ∀ i ∈ C, ∀ j ∈ C, i ≡ j [MOD ∏ u ∈ U, u]) :
    (C.card : ℝ) ≤ 1 + (N : ℝ) / modulusProd U := by
  let r := ∏ u ∈ U, u
  have hcard : C.card ≤ (range (N / r + 1)).card := by
    refine card_le_card_of_injOn (fun i => i / r) ?_ ?_
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hC hi)).le))
    · intro i hi j hj hij
      exact Nat.ext_div_modEq hij (hcong i hi j hj)
  rw [card_range] at hcard
  have hcast : (C.card : ℝ) ≤ (↑(N / r + 1) : ℝ) := by exact_mod_cast hcard
  rw [Nat.cast_add, Nat.cast_one, add_comm] at hcast
  have hr : (r : ℝ) = modulusProd U := Nat.cast_prod _ _
  rw [← hr]
  exact hcast.trans (add_le_add_right Nat.cast_div_le _)

/-- A fresh coordinate law gives the weighted one-step hypothesis of
pinned_raw_moment. The set C of candidate coordinates after revealing U
may depend on the observations in W. Each fresh contribution X j need
only have the prescribed conditional mean, with no independence across j. -/
theorem count_step_of_fresh {N : ℕ} {V : Finset ℕ} {C : Ω → Finset ℕ}
    {X : ℕ → Ω → ℝ} {Z R : Ω → ℝ}
    (hw : 1 ≤ w) (hp : ∀ x ∈ B, 0 ≤ p x)
    (hZ : ∀ x ∈ B, 0 ≤ Z x) (hzobs : readsOnly obs W Z)
    (hC : ∀ x ∈ B, C x ⊆ range N)
    (hCobs : ∀ x y, (∀ i ∈ W, obs i x = obs i y) → C x = C y)
    (hcong : ∀ x ∈ B, ∀ i ∈ C x, ∀ j ∈ C x, i ≡ j [MOD ∏ u ∈ S ∪ U, u])
    (hR : ∀ x ∈ B, R x ≤ (∑ j ∈ C x, X j x) / (∏ i ∈ U, sampleRate w i))
    (hfresh : ∀ j ∈ range N, ∀ D' : Ω → ℝ, (∀ x ∈ B, 0 ≤ D' x) → readsOnly obs W D' →
      (∑ x ∈ B, p x * D' x * X j x) = (∑ x ∈ B, p x * D' x) / modulusProd V) :
    (∑ x ∈ B, p x * Z x * R x) ≤
      ((1 + (N : ℝ) / modulusProd (S ∪ U)) / (∏ i ∈ U, sampleRate w i)) *
        (1 / modulusProd V) * ∑ x ∈ B, p x * Z x := by
  let q := ∏ i ∈ U, sampleRate w i
  have hcard (x) (hx : x ∈ B) := single_class_cap (hC x hx) (hcong x hx)
  let D' := fun j x => if j ∈ C x then Z x else 0
  have hD (j) : ∀ x ∈ B, 0 ≤ D' j x := by
    intro x hx
    unfold D'
    split
    · exact hZ x hx
    · exact le_rfl
  have hdr (j) : readsOnly obs W (D' j) := by
    intro x y hxy
    unfold D'
    rw [hCobs x y hxy, hzobs x y hxy]
  have htot (Y' : ℕ → Ω → ℝ) :
      (∑ x ∈ B, p x * Z x * ∑ j ∈ C x, Y' j x) =
        ∑ j ∈ range N, ∑ x ∈ B, p x * D' j x * Y' j x := by
    rw [sum_comm (s := range N)]
    refine sum_congr rfl fun x hx => ?_
    simp only [D', mul_ite, ite_mul, mul_zero, zero_mul]
    rw [sum_ite_mem, inter_eq_right.mpr (hC x hx), mul_sum]
  have hfin : (∑ x ∈ B, p x * Z x * ∑ j ∈ C x, X j x) =
      (∑ x ∈ B, p x * Z x * (C x).card) / modulusProd V := by
    rw [htot X]
    have hone := htot (fun _ _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at hone
    rw [hone, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    exact (hfresh j hj (D' j) (hD j) (hdr j)).trans (div_eq_mul_inv ..)
  have hq : 0 ≤ q :=
    prod_nonneg fun i _ => div_nonneg (Real.rpow_nonneg (zero_le_one.trans hw) _) (Nat.cast_nonneg i)
  have hV : 0 ≤ modulusProd V := by unfold modulusProd; positivity
  calc
    _ ≤ (∑ x ∈ B, p x * Z x * ∑ j ∈ C x, X j x) / q := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_le_sum fun x hx => ?_
      rw [mul_assoc (p x * Z x) _ q⁻¹, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hR x hx) (mul_nonneg (hp x hx) (hZ x hx))
    _ = _ := by rw [hfin]
    _ ≤ ((∑ x ∈ B, p x * Z x) * (1 + (N : ℝ) / modulusProd (S ∪ U))) / modulusProd V / q := by
      refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hV) hq
      rw [sum_mul]
      exact sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (hcard x hx) (mul_nonneg (hp x hx) (hZ x hx))
    _ = _ := by unfold q; ring

/-- An explicit false-alarm bound for one pin. At each exposure W, the
hypothesis gives the candidate progression, a pointwise domination of
the summand, and the conditional first moment for each fresh coordinate.
No high-moment or concentration estimate is assumed. -/
theorem pinned_tail_of_fresh {N : ℕ} {ε v : ℝ}
    (hw : 1 ≤ w) (hN : 0 < N) (hv : 0 < v) (hε : 0 < ε)
    (hd : Disjoint S E) (hpos : ∀ i ∈ S ∪ E, 0 < (i : ℝ))
    (hp : ∀ x ∈ B, 0 ≤ p x) (hB : ∑ x ∈ B, p x = 1)
    (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (hY : ∀ T ∈ F, ∀ x ∈ B, 0 ≤ Y T x)
    (hobs : ∀ T ∈ F, readsOnly obs T (Y T))
    (henv : ∀ T ∈ F, ∀ U ⊆ T, modulusProd (S ∪ U) ≤ N * w ^ (((S ∪ U).card : ℝ) / 4))
    (hstep : ∀ W ⊆ E, W.card ≤ h * m → ∀ T ∈ F,
      ∃ (C : Ω → Finset ℕ) (X : ℕ → Ω → ℝ),
        (∀ x ∈ B, C x ⊆ range N) ∧
        (∀ x y, (∀ i ∈ W, obs i x = obs i y) → C x = C y) ∧
        (∀ x ∈ B, ∀ i ∈ C x, ∀ j ∈ C x, i ≡ j [MOD ∏ u ∈ S ∪ (T ∩ W), u]) ∧
        (∀ x ∈ B, Y T x ≤ (∑ j ∈ C x, X j x) / (∏ i ∈ T ∩ W, sampleRate w i)) ∧
        (∀ j ∈ range N, ∀ Z : Ω → ℝ, (∀ x ∈ B, 0 ≤ Z x) → readsOnly obs W Z →
          (∑ x ∈ B, p x * Z x * X j x) =
            (∑ x ∈ B, p x * Z x) / modulusProd (T \ W))) :
    (∑ x ∈ B with ε / 4 * (N * v) * (∏ i ∈ S, pinWeight w i) < (∑ T ∈ F, Y T x),
        p x) ≤
      (8 * (2 ^ (h * m) * ∏ i ∈ E, (1 + 1 / (i : ℝ))) / (ε * v) *
        w ^ (-(S.card : ℝ) / 4)) ^ h := by
  have hJ : 0 < (N : ℝ) := by exact_mod_cast hN
  refine pinned_tail_of_raw hw hJ hv hε (fun i hi => hpos i (mem_union_left E hi)) hp hY ?_
  refine pinned_raw_moment hw hJ.le hd hpos hp hB hF hm hY hobs henv ?_
  intro W hW hcard Z hZ hZobs T hT
  obtain ⟨C, X, hC, hCobs, hcong, hR, hfresh⟩ := hstep W hW hcard T hT
  exact count_step_of_fresh hw hp hZ hZobs hC hCobs hcong hR hfresh

end PrimeCover.Sampling
