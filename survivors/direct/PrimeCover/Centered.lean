/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Moments

@[expose] public section

/-! # Centred moments by repeated incidences

Retain the whole power of the overlap size in the one-step estimate.
For any tuple, summing overlap sizes in any fixed order gives the number
of incidences minus the size of the union. If no position is isolated,
this surplus is at least half the tuple length. Thus the calculation
does not require a union bound over permutations or over rooted forests.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling

variable {h n m : ℕ} {E : Finset ℕ} {F : Finset (Finset ℕ)}

/-- Total number of visits to a coordinate after its first occurrence. -/
def repetitions (t : Fin n → Finset ℕ) : ℕ :=
  (∑ i, (t i).card) - (univ.biUnion t).card

theorem repetitions_cons (T : Finset ℕ) (t : Fin n → Finset ℕ) :
    repetitions (Fin.cons (α := fun _ => Finset ℕ) T t) =
      (T ∩ univ.biUnion t).card + repetitions t := by
  have hunion : univ.biUnion (Fin.cons (α := fun _ => Finset ℕ) T t) =
      T ∪ univ.biUnion t := by
    ext k
    simp only [mem_biUnion, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => exact Or.inl (by simpa using hi)
      | succ i => exact Or.inr ⟨i, by simpa using hi⟩
    · rintro (hk | ⟨i, hi⟩)
      · exact ⟨0, by simpa using hk⟩
      · exact ⟨i.succ, by simpa using hi⟩
  unfold repetitions
  rw [hunion, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hsum : (univ.biUnion t).card ≤ ∑ i, (t i).card := card_biUnion_le
  have hcard := card_union_add_card_inter T (univ.biUnion t)
  omega

/-- If every position repeats some coordinate used by another position,
the number of repetitions is at least half the tuple length. -/
theorem length_le_twice_repetitions (t : Fin n → Finset ℕ)
    (ht : ∀ i, ¬ Disjoint (t i) ((univ.erase i).biUnion t)) :
    n ≤ 2 * repetitions t := by
  let U := univ.biUnion t
  let D (k : ℕ) := univ.filter fun i => k ∈ t i
  have count : ∑ k ∈ U, (D k).card = ∑ i, (t i).card := by
    simp only [D, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have heq : U.filter (· ∈ t i) = t i := by
      ext k
      rw [mem_filter]
      exact ⟨And.right, fun hk => ⟨mem_biUnion.mpr ⟨i, mem_univ _, hk⟩, hk⟩⟩
    rw [← card_filter, heq]
  let V := U.filter fun k => 1 < (D k).card
  have hall : univ ⊆ V.biUnion D := by
    intro i _
    obtain ⟨k, hi, hj⟩ := not_disjoint_iff.mp (ht i)
    obtain ⟨j, hj, hjk⟩ := mem_biUnion.mp hj
    have hi' : i ∈ D k := mem_filter.mpr ⟨mem_univ _, hi⟩
    have hj' : j ∈ D k := mem_filter.mpr ⟨mem_univ _, hjk⟩
    have hk : k ∈ U := mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
    exact mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨hk,
      one_lt_card.mpr ⟨j, hj', i, hi', (mem_erase.mp hj).1⟩⟩, hi'⟩
  have hl : n ≤ ∑ k ∈ V, (D k).card := by
    simpa using (card_le_card hall).trans card_biUnion_le
  have htot : (∑ k ∈ V, (D k).card) + 2 * U.card ≤ 2 * ∑ k ∈ U, (D k).card := by
    unfold V
    rw [sum_filter, Nat.mul_comm 2 U.card, ← sum_const_nat (s := U) (m := 2) (f := fun _ => 2)
      (fun _ _ => rfl), ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hk
    have hpos : 0 < (D k).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    split <;> omega
  rw [count] at htot
  change n ≤ 2 * ((∑ i, (t i).card) - U.card)
  omega

variable {Ω A : Type*} {B : Finset Ω} {p : Ω → ℝ} {obs : ℕ → Ω → A}
  {Y : Finset ℕ → Ω → ℝ} {c L : ℝ}

/-- Products of local observations depend only on the union. -/
theorem readsOnly_prod (t : Fin n → F) (I : Finset (Fin n))
    (hobs : ∀ T ∈ F, readsOnly obs T (Y T)) :
    readsOnly obs (I.biUnion fun i => (t i).val)
      (fun x => ∏ i ∈ I, Y (t i).val x) := by
  intro x y hxy
  exact prod_congr rfl fun i hi => hobs _ (t i).property x y fun k hk =>
    hxy k (mem_biUnion.mpr ⟨i, hi, hk⟩)

/-- A one-step exposure bound controls all absolute moments charged by
the full multiplicity surplus. No centring hypothesis is needed here. -/
theorem repeated_moment (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hB : ∑ x ∈ B, p x = 1)
    (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (hobs : ∀ T ∈ F, readsOnly obs T (Y T))
    (hstep : ∀ W ⊆ E, W.card ≤ h * m → ∀ Z : Ω → ℝ, (∀ x ∈ B, 0 ≤ Z x) →
      readsOnly obs W Z →
      (∑ T ∈ F, c ^ (2 * (T ∩ W).card) *
        ∑ x ∈ B, p x * Z x * |Y T x|) ≤ L * ∑ x ∈ B, p x * Z x)
    (hn : n ≤ h) :
    (∑ t : Fin n → F, c ^ (2 * repetitions (fun i => (t i).val)) *
      ∑ x ∈ B, p x * ∏ i, |Y (t i).val x|) ≤ L ^ n := by
  induction n with
  | zero => simp [repetitions, hB]
  | succ n ih =>
    let G (t : Fin (n+1) → F) :=
      c ^ (2 * repetitions (fun i => (t i).val)) *
        ∑ x ∈ B, p x * ∏ i, |Y (t i).val x|
    change (∑ t, G t) ≤ _
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => F)) G,
      Fintype.sum_prod_type, sum_comm, pow_succ' L]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) hL)
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    let a := fun i => (t i).val
    let W := univ.biUnion a
    let Z := fun x => ∏ i, |Y (t i).val x|
    have hw : W ⊆ E := by
      intro k hk
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hk
      exact hF _ (t i).property hi
    have hcard : W.card ≤ h * m := by
      refine le_trans card_biUnion_le (le_trans
        (sum_le_sum fun i _ => hm _ (t i).property) ?_)
      simpa using Nat.mul_le_mul_right m (show n ≤ h by omega)
    have hz : readsOnly obs W Z :=
      readsOnly_prod (Y := fun T x => |Y T x|) t univ
        (fun T hT x y hxy => congrArg abs (hobs T hT x y hxy))
    have hs := hstep W hw hcard Z (fun x _ => prod_nonneg fun i _ => abs_nonneg _) hz
    calc
      _ = c ^ (2 * repetitions a) *
          ∑ T ∈ F, c ^ (2 * (T ∩ W).card) *
            ∑ x ∈ B, p x * Z x * |Y T x| := by
        rw [mul_sum, ← sum_coe_sort F]
        refine sum_congr rfl fun T _ => ?_
        have he : (fun i => ((Fin.consEquiv (fun _ : Fin (n+1) => F)) (T,t) i).val) =
            Fin.cons (α := fun _ => Finset ℕ) T.val a := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            change (Fin.cons (α := fun _ => F) T t i.succ).val = _
            rw [Fin.cons_succ, Fin.cons_succ]
        unfold G
        rw [he, repetitions_cons, Nat.mul_add, pow_add, mul_comm (c ^ (2 * _)), mul_assoc]
        refine congrArg (fun r : ℝ => c ^ (2 * repetitions a) *
            (c ^ (2 * (T.val ∩ W).card) * r)) ?_
        refine sum_congr rfl fun x _ => ?_
        change p x * (∏ i, |Y (Fin.cons (α := fun _ => F) T t i).val x|) = _
        rw [Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, Z]
        ring
      _ ≤ c ^ (2 * repetitions a) * (L * ∑ x ∈ B, p x * Z x) :=
        mul_le_mul_of_nonneg_left hs (pow_nonneg hc _)
      _ = _ := by rw [mul_left_comm]

/-- Even centred moments of a sum of local random variables.

The first condition is tested against arbitrary functions of disjoint
coordinates. The second is a conditional *first* absolute moment bound.
The hypotheses only involve at most h*m revealed coordinates. -/
theorem centered_moment (heven : Even h) (hc : 1 ≤ c) (hL : 0 ≤ L)
    (hp : ∀ x ∈ B, 0 ≤ p x) (hB : ∑ x ∈ B, p x = 1)
    (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, T.card ≤ m)
    (hobs : ∀ T ∈ F, readsOnly obs T (Y T))
    (hzero : ∀ W ⊆ E, W.card ≤ h * m → ∀ T ∈ F, Disjoint T W →
      ∀ Z : Ω → ℝ, readsOnly obs W Z → ∑ x ∈ B, p x * Z x * Y T x = 0)
    (hstep : ∀ W ⊆ E, W.card ≤ h * m → ∀ Z : Ω → ℝ, (∀ x ∈ B, 0 ≤ Z x) →
      readsOnly obs W Z →
      (∑ T ∈ F, c ^ (2 * (T ∩ W).card) *
        ∑ x ∈ B, p x * Z x * |Y T x|) ≤ L * ∑ x ∈ B, p x * Z x) :
    (∑ x ∈ B, p x * |∑ T ∈ F, Y T x| ^ h) ≤ (L / c) ^ h := by
  have hc₀ := zero_lt_one.trans_le hc
  rw [div_pow, le_div_iff₀ (pow_pos hc₀ h), mul_comm]
  have hexp (x) : |∑ T ∈ F, Y T x| ^ h =
      ∑ t : Fin h → F, ∏ i, Y (t i).val x := by
    rw [heven.pow_abs]
    have ht := Fintype.prod_sum (κ := fun _ : Fin h => F)
      (fun (_ : Fin h) (T : F) => Y T.val x)
    rw [← ht, prod_const, card_univ, Fintype.card_fin]
    rw [sum_coe_sort F (fun T => Y T x)]
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (repeated_moment hc₀.le hL hB hF hm hobs hstep le_rfl)
  refine sum_le_sum fun t _ => ?_
  rw [← mul_sum]
  let a := fun i => (t i).val
  have hnonneg : 0 ≤ ∑ x ∈ B, p x * ∏ i, |Y (t i).val x| :=
    sum_nonneg fun x hx => mul_nonneg (hp x hx) (prod_nonneg fun _ _ => abs_nonneg _)
  by_cases hi : ∃ i, Disjoint (a i) ((univ.erase i).biUnion a)
  · obtain ⟨i, hi⟩ := hi
    let W := (univ.erase i).biUnion a
    have hw : W ⊆ E := by
      intro k hk
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hk
      exact hF _ (t j).property hj
    have hcard : W.card ≤ h * m := by
      have hle : W ⊆ univ.biUnion a := biUnion_subset_biUnion_of_subset_left a (erase_subset i _)
      refine (card_le_card hle).trans (card_biUnion_le.trans
        ((sum_le_sum fun j _ => hm _ (t j).property).trans ?_))
      simp
    have hz := hzero W hw hcard _ (t i).property hi _
      (readsOnly_prod t (univ.erase i) hobs)
    simp only [mul_assoc, prod_erase_mul _ _ (mem_univ i)] at hz
    rw [hz, mul_zero]
    exact mul_nonneg (pow_nonneg hc₀.le _) hnonneg
  · push Not at hi
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc₀.le h))
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc
        (length_le_twice_repetitions a hi)) hnonneg)
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hp x hx)
    rw [← Finset.abs_prod]
    exact le_abs_self _

end PrimeCover.Sampling
