/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.CenteredSample

@[expose] public section

/-! # Joint law of uniform residue classes and independent sample indicators

On a fixed finite set E of large primes the observation at each index is
a residue and a Bool. The first is uniform and the second is Bernoulli
with the specified inclusion probability. Independence is proved by
swapping coordinates between two copies of this product space.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel

abbrev Atom := ℕ × Bool
abbrev State (E : Finset ℕ) := E → Atom
def atoms (i : ℕ) : Finset Atom := range i ×ˢ univ
def worlds (E : Finset ℕ) : Finset (State E) :=
  Fintype.piFinset (fun i : E => atoms i.val)

def localMass (w : ℝ) (i : ℕ) (a : Atom) : ℝ :=
  (if a.2 then sampleRate w i else 1 - sampleRate w i) / i

def density (E : Finset ℕ) (w : ℝ) (x : State E) : ℝ :=
  ∏ i : E, localMass w i.val (x i)

def obs (E : Finset ℕ) (i : ℕ) (x : State E) : Atom :=
  if h : i ∈ E then x ⟨i,h⟩ else (0,false)

def pulse (w : ℝ) (i j : ℕ) (a : Atom) : ℝ :=
  if a.1 = j % i ∧ a.2 = true then (sampleRate w i)⁻¹ else 0

def score (E : Finset ℕ) (w : ℝ) (T : Finset ℕ) (j : ℕ) (x : State E) : ℝ :=
  ∏ i ∈ T, pulse w i j (obs E i x)

def count (E : Finset ℕ) (w : ℝ) (A T : Finset ℕ) (x : State E) : ℝ :=
  ∑ j ∈ A, score E w T j x

variable {E V W T A : Finset ℕ} {w : ℝ}

theorem localMass_total (w : ℝ) {i : ℕ} (hi : 0 < i) :
    ∑ a ∈ atoms i, localMass w i a = 1 := by
  have hpos : (0 : ℝ) < i := by exact_mod_cast hi
  simp only [atoms, sum_product, Fintype.sum_bool, localMass,
    ite_true, Bool.false_eq_true, ite_false, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

theorem localMass_score (hw : 1 ≤ w) {i : ℕ} (hi : w < (i : ℝ)) (j : ℕ) :
    (∑ a ∈ atoms i, localMass w i a * pulse w i j a) = 1 / (i : ℝ) := by
  have hpos : (0 : ℝ) < i := (zero_lt_one.trans_le hw).trans hi
  have hmod : j % i ∈ range i := mem_range.mpr (Nat.mod_lt _ (by exact_mod_cast hpos))
  have hρ := sampleRate_pos hw hi
  simp only [atoms, sum_product, Fintype.sum_bool, localMass, pulse,
    ite_true, Bool.false_eq_true, ite_false, and_true, and_false, mul_zero, add_zero,
    mul_ite, sum_ite_eq', ite_eq_left hmod]
  field_simp

theorem density_nonneg (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ)) (x : State E) :
    0 ≤ density E w x := by
  refine prod_nonneg fun i _ => div_nonneg ?_ (Nat.cast_nonneg _)
  split
  · exact (sampleRate_pos hw (hE i i.property)).le
  · exact sub_nonneg.mpr (sampleRate_le_one hw (hE i i.property))

theorem density_total (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ)) :
    ∑ x ∈ worlds E, density E w x = 1 := by
  unfold density worlds
  rw [← prod_univ_sum (fun i : E => atoms i.val) (fun i a => localMass w i.val a)]
  exact prod_eq_one fun i _ => localMass_total w (by
    exact_mod_cast ((zero_lt_one.trans_le hw).trans (hE i i.property)))

theorem score_mean (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ)) (hV : V ⊆ E) (j : ℕ) :
    ∑ x ∈ worlds E, density E w x * score E w V j x = 1 / modulusProd V := by
  let g (i : ℕ) (a : Atom) := if i ∈ V then pulse w i j a else 1
  have hg (x : State E) : score E w V j x = ∏ i : E, g i.val (x i) := by
    calc
      _ = ∏ i ∈ E, g i (obs E i x) := by
        unfold score g
        rw [prod_ite_mem, inter_eq_right.mpr hV]
      _ = _ := by
        rw [← prod_coe_sort E (fun i => g i (obs E i x))]
        exact prod_congr rfl fun i _ => by rw [obs, dite_eq_left i.property]
  have hm (i : E) : (∑ a ∈ atoms i.val, localMass w i.val a * g i.val a) =
      if i.val ∈ V then 1 / (i.val : ℝ) else 1 := by
    by_cases hi : i.val ∈ V
    · simpa only [g, ite_eq_left hi] using localMass_score hw (hE i i.property) j
    · have hpos := (zero_lt_one.trans_le hw).trans (hE i i.property)
      simpa only [g, ite_eq_right hi, mul_one] using localMass_total w
        (show 0 < i.val by exact_mod_cast hpos)
  simp_rw [hg, density, ← prod_mul_distrib]
  unfold worlds
  rw [← prod_univ_sum (fun i : E => atoms i.val)
    (fun i a => localMass w i.val a * g i.val a)]
  simp_rw [hm]
  rw [prod_coe_sort E (fun i => if i ∈ V then 1 / (i : ℝ) else 1), prod_ite_mem,
    inter_eq_right.mpr hV, prod_div_distrib, prod_const_one, modulusProd]

theorem score_reads (E : Finset ℕ) (w : ℝ) (V : Finset ℕ) (j : ℕ) :
    readsOnly (obs E) V (score E w V j) := by
  intro x y hxy
  exact prod_congr rfl fun i hi => congrArg (pulse w i j) (hxy i hi)

theorem count_reads (E : Finset ℕ) (w : ℝ) (A T : Finset ℕ) :
    readsOnly (obs E) T (count E w A T) := by
  intro x y hxy
  exact sum_congr rfl fun j _ => score_reads E w T j x y hxy

theorem score_nonneg (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ)) (hT : T ⊆ E)
    (j : ℕ) (x : State E) : 0 ≤ score E w T j x := by
  refine prod_nonneg fun i hi => ?_
  unfold pulse
  split
  · exact inv_nonneg.mpr (sampleRate_pos hw (hE i (hT hi))).le
  · exact le_rfl

theorem count_nonneg (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ)) (hT : T ⊆ E)
    (A : Finset ℕ) (x : State E) : 0 ≤ count E w A T x :=
  sum_nonneg fun j _ => score_nonneg hw hE hT j x

private def mix (V : Finset ℕ) (x y : State E) : State E :=
  fun i => if i.val ∈ V then y i else x i

private def exchange (V : Finset ℕ) (r : State E × State E) : State E × State E :=
  (mix V r.1 r.2, mix V r.2 r.1)

private theorem mix_mem (V : Finset ℕ) {x y : State E}
    (hx : x ∈ worlds E) (hy : y ∈ worlds E) : mix V x y ∈ worlds E := by
  apply Fintype.mem_piFinset.mpr
  intro i
  unfold mix
  split
  · exact Fintype.mem_piFinset.mp hy i
  · exact Fintype.mem_piFinset.mp hx i

private theorem exchange_mem (V : Finset ℕ) (r : State E × State E)
    (hr : r ∈ worlds E ×ˢ worlds E) : exchange V r ∈ worlds E ×ˢ worlds E := by
  obtain ⟨h, k⟩ := mem_product.mp hr
  exact mem_product.mpr ⟨mix_mem V h k, mix_mem V k h⟩

private theorem exchange_twice (V : Finset ℕ) (r : State E × State E) :
    exchange V (exchange V r) = r := by
  ext i <;> by_cases hi : i.val ∈ V <;> simp [exchange, mix, hi]

private theorem density_exchange (w : ℝ) (V : Finset ℕ) (x y : State E) :
    density E w (mix V x y) * density E w (mix V y x) =
      density E w x * density E w y := by
  unfold density
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i.val ∈ V <;> simp [mix, hi, mul_comm]

/-- Independence in the concrete product law by a coordinate swap.
The test function Z can be signed. -/
theorem disjoint_mean (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ))
    {Z X : State E → ℝ} (hZ : readsOnly (obs E) W Z)
    (hX : readsOnly (obs E) V X) (hd : Disjoint V W) :
    (∑ x ∈ worlds E, density E w x * Z x * X x) =
      (∑ x ∈ worlds E, density E w x * Z x) * ∑ x ∈ worlds E, density E w x * X x := by
  let f := fun r : State E × State E =>
    density E w r.1 * Z r.1 * X r.1 * density E w r.2
  let g := fun r : State E × State E =>
    density E w r.1 * Z r.1 * (density E w r.2 * X r.2)
  have heq : (∑ r ∈ worlds E ×ˢ worlds E, f r) = ∑ r ∈ worlds E ×ˢ worlds E, g r := by
    refine sum_bij' (fun r _ => exchange V r) (fun r _ => exchange V r)
      (exchange_mem V) (exchange_mem V) (fun r _ => exchange_twice V r)
      (fun r _ => exchange_twice V r) ?_
    intro r _
    have hz : Z (mix V r.1 r.2) = Z r.1 := by
      refine hZ _ _ fun i hi => ?_
      have hn : i ∉ V := fun hv => disjoint_left.mp hd hv hi
      by_cases he : i ∈ E <;> simp [obs, mix, he, hn]
    have hx : X (mix V r.2 r.1) = X r.1 := by
      refine hX _ _ fun i hi => ?_
      by_cases he : i ∈ E <;> simp [obs, mix, he, hi]
    change _ = density E w (mix V r.1 r.2) * Z (mix V r.1 r.2) *
      (density E w (mix V r.2 r.1) * X (mix V r.2 r.1))
    rw [hz, hx, mul_mul_mul_comm, density_exchange]
    unfold f
    ring
  rw [← mul_one (∑ x ∈ worlds E, density E w x * Z x * X x),
    ← density_total hw hE, sum_mul_sum, sum_mul_sum]
  simpa only [sum_product, f, g] using heq

theorem fresh_mean (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ)) (hV : V ⊆ E)
    (hd : Disjoint V W) (j : ℕ) {Z : State E → ℝ} (hZ : readsOnly (obs E) W Z) :
    (∑ x ∈ worlds E, density E w x * Z x * score E w V j x) =
      (∑ x ∈ worlds E, density E w x * Z x) / modulusProd V := by
  rw [disjoint_mean hw hE hZ (score_reads _ _ _ _) hd, score_mean hw hE hV,
      one_div, ← div_eq_mul_inv]

theorem count_mean (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ)) (hT : T ⊆ E)
    (hd : Disjoint T W) (A : Finset ℕ) {Z : State E → ℝ} (hZ : readsOnly (obs E) W Z) :
    (∑ x ∈ worlds E, density E w x * Z x * count E w A T x) =
      (∑ x ∈ worlds E, density E w x * Z x) * (A.card / modulusProd T) := by
  simp only [count, mul_sum]
  rw [sum_comm]
  simp_rw [fresh_mean hw hE hT hd _ hZ, sum_const, nsmul_eq_mul]
  ring

/-- One sample can supply a fixed set of coordinates of an independent
copy without changing its law. -/
theorem mix_bound (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ)) (V : Finset ℕ)
    (G : State E → ℝ) {L : ℝ}
    (hG : ∀ y ∈ worlds E, (∑ x ∈ worlds E, density E w x *
      G (fun i => if i.val ∈ V then y i else x i)) ≤ L) :
    (∑ x ∈ worlds E, density E w x * G x) ≤ L := by
  let f := fun r : State E × State E =>
    density E w r.1 * G r.1 * density E w r.2
  let g := fun r : State E × State E =>
    density E w r.2 * (density E w r.1 * G (mix V r.1 r.2))
  have heq : (∑ r ∈ worlds E ×ˢ worlds E, f r) = ∑ r ∈ worlds E ×ˢ worlds E, g r := by
    refine sum_bij' (fun r _ => exchange V r) (fun r _ => exchange V r)
      (exchange_mem V) (exchange_mem V) (fun r _ => exchange_twice V r)
      (fun r _ => exchange_twice V r) ?_
    intro r _
    have hmix : mix V (exchange V r).1 (exchange V r).2 = r.1 :=
      congrArg Prod.fst (exchange_twice V r)
    unfold g
    rw [hmix, ← mul_assoc, mul_comm (density E w (exchange V r).2)]
    change _ = density E w (mix V r.1 r.2) * density E w (mix V r.2 r.1) * G r.1
    rw [density_exchange]
    unfold f
    ring
  calc
    _ = ∑ r ∈ worlds E ×ˢ worlds E, f r := by
      rw [sum_product]
      simp only [f, ← mul_sum, density_total hw hE, mul_one]
    _ = ∑ r ∈ worlds E ×ˢ worlds E, g r := heq
    _ ≤ ∑ y ∈ worlds E, density E w y * L := by
      rw [sum_product, sum_comm]
      refine sum_le_sum fun y hy => ?_
      simp only [g]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hG y hy) (density_nonneg hw hE y)
    _ = L := by rw [← sum_mul, density_total hw hE, one_mul]

end NullModel

end PrimeCover.Sampling
