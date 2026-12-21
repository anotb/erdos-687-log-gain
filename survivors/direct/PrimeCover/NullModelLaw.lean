/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelCounts

@[expose] public section

/-! # The comparison distribution in the coordinates of the detection lemma

Each outcome consists of a residue assignment and a separately drawn
subset. Relate the product law on pairs to this iterated expectation.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel
open scoped Classical

abbrev Assignment (E : Finset ℕ) := E → ℕ

def draws (E : Finset ℕ) : Finset (Assignment E) :=
  Fintype.piFinset (fun i : E => range i.val)

def extend (E : Finset ℕ) (a : Assignment E) (i : ℕ) : ℕ :=
  if h : i ∈ E then a ⟨i,h⟩ else 0

def reps (E : Finset ℕ) (x : State E) (i : ℕ) : ℕ := (obs E i x).1
def picked (E : Finset ℕ) (x : State E) : Finset ℕ :=
  E.filter fun i => (obs E i x).2 = true

def join (E : Finset ℕ) (a : Assignment E) (I : Finset ℕ) : State E :=
  fun i => (a i, decide (i.val ∈ I))

variable {E I : Finset ℕ} {a : Assignment E} {x : State E} {w : ℝ}

theorem join_mem (ha : a ∈ draws E) (I : Finset ℕ) : join E a I ∈ worlds E :=
  Fintype.mem_piFinset.mpr fun i =>
    mem_product.mpr ⟨Fintype.mem_piFinset.mp ha i, mem_univ _⟩

theorem fst_mem (hx : x ∈ worlds E) : (fun i => (x i).1) ∈ draws E :=
  Fintype.mem_piFinset.mpr fun i => (mem_product.mp (Fintype.mem_piFinset.mp hx i)).1

theorem reps_join (a : Assignment E) (I : Finset ℕ) :
    reps E (join E a I) = extend E a := by
  funext i
  by_cases hi : i ∈ E <;> simp [reps, obs, join, extend, hi]

theorem picked_join (a : Assignment E) (hI : I ⊆ E) : picked E (join E a I) = I := by
  ext i
  by_cases hi : i ∈ E
  · rw [picked, mem_filter]
    simp [obs, join, hi]
  · simp [picked, hi, show i ∉ I from fun h => hi (hI h)]

theorem join_picked (x : State E) : join E (fun i => (x i).1) (picked E x) = x := by
  funext i
  have hh : i.val ∈ picked E x ↔ (x i).2 = true := by
    rw [picked, mem_filter]
    simp [obs, i.property]
  simp [join, hh]

theorem density_join (w : ℝ) (a : Assignment E) (hI : I ⊆ E) :
    density E w (join E a I) = mass E (sampleRate w) I / modulusProd E := by
  let q := fun i => if i ∈ I then sampleRate w i else 1 - sampleRate w i
  have hq : (∏ i ∈ E, q i) = mass E (sampleRate w) I := by
    rw [← prod_sdiff hI, mass, mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact prod_congr rfl fun i hi => ite_eq_left hi
    · exact prod_congr rfl fun i hi => ite_eq_right ((mem_sdiff.mp hi).2)
  have he : density E w (join E a I) = ∏ i : E, q i / (i.val : ℝ) := by
    refine prod_congr rfl fun i _ => ?_
    simp only [localMass, join, decide_eq_true_eq, q]
  rw [he, prod_div_distrib, prod_coe_sort, prod_coe_sort E (fun i => (i : ℝ)), hq, modulusProd]

/-- Uniformly select one class at each prime and then use the original
sampling probabilities of the detection lemma. This is exactly the joint
law used for the moment estimates. -/
theorem average_event (E : Finset ℕ) (w : ℝ) (D : (ℕ → ℕ) → Finset ℕ → Prop) :
    (∑ a ∈ draws E, eventMass E (sampleRate w) (D (extend E a))) / modulusProd E =
      ∑ x ∈ worlds E, if D (reps E x) (picked E x) then density E w x else 0 := by
  classical
  let f := fun r : Assignment E × Finset ℕ =>
    if D (extend E r.1) r.2 then mass E (sampleRate w) r.2 / modulusProd E else 0
  calc
    _ = ∑ r ∈ draws E ×ˢ E.powerset, f r := by
      rw [sum_product, div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [eventMass, sum_mul]
      refine sum_congr rfl fun I _ => ?_
      simp only [f, ite_mul, zero_mul, div_eq_mul_inv]
    _ = _ := by
      refine sum_bij' (fun r _ => join E r.1 r.2)
        (fun x _ => ((fun i => (x i).1), picked E x))
        (fun r hr => join_mem (mem_product.mp hr).1 _)
        (fun x hx => mem_product.mpr ⟨fst_mem hx, mem_powerset.mpr (filter_subset _ _)⟩)
        ?_ (fun x _ => join_picked x) ?_
      · intro r hr
        rw [picked_join _ (mem_powerset.mp (mem_product.mp hr).2)]
        rfl
      · intro r hr
        have hI := mem_powerset.mp (mem_product.mp hr).2
        rw [reps_join, picked_join _ hI, density_join _ _ hI]

/-- Positions with a fixed residue at each requested coordinate. -/
def hits (A : Finset ℕ) (a : ℕ → ℕ) (T : Finset ℕ) : Finset ℕ :=
  A.filter fun j => ∀ i ∈ T, a i = j % i

def row (A : Finset ℕ) (a : ℕ → ℕ) (T : Finset ℕ) : ℝ :=
  (hits A a T).card

def remaining (F : Finset (Finset ℕ)) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (F.filter fun T => S ⊆ T).image fun T => T \ S

variable {T S : Finset ℕ} {F : Finset (Finset ℕ)}

theorem count_eq (hT : T ⊆ E) (A : Finset ℕ) (w : ℝ) (x : State E) :
    count E w A T x = row A (reps E x) T * sampleWeight (sampleRate w) T (picked E x) := by
  have hscore (j : ℕ) : score E w T j x =
      if ∀ i ∈ T, reps E x i = j % i then sampleWeight (sampleRate w) T (picked E x)
      else 0 := by
    have he :
        (∀ i ∈ T, obs E i x = (j % i, true)) ↔
        ((∀ i ∈ T, reps E x i = j % i) ∧ T ⊆ picked E x) := by
      constructor
      · intro h
        exact ⟨fun i hi => congrArg Prod.fst (h i hi), fun i hi =>
          mem_filter.mpr ⟨hT hi, congrArg Prod.snd (h i hi)⟩⟩
      · rintro ⟨h, h'⟩ i hi
        exact Prod.ext (h i hi) (mem_filter.mp (h' hi)).2
    simp only [score_eq_ite, he, sampleWeight, one_div, ite_and]
  unfold count row hits
  simp_rw [hscore]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- Remove already fixed coordinates from each summand. On the remaining
coordinates two worlds must agree, while on S the classes and sample
indicators may be arbitrary. -/
theorem estimator_eq (hF : ∀ T ∈ F, T ⊆ E)
    (S A : Finset ℕ) (w : ℝ) (x y : State E)
    (hxy : ∀ i ∈ E \ S, obs E i x = obs E i y) :
    estimator F (row A (reps E y)) (sampleRate w) S (picked E y) =
      ∑ U ∈ remaining F S, count E w (hits A (reps E y) S) U x := by
  have hinj : Set.InjOn (fun T => T \ S)
      (↑(F.filter fun T => S ⊆ T) : Set (Finset ℕ)) := by
    intro T hT V hV hv
    have ht : S ⊆ T := (mem_filter.mp hT).2
    have hu : S ⊆ V := (mem_filter.mp hV).2
    change T \ S = V \ S at hv
    ext i
    by_cases hi : i ∈ S
    · exact ⟨fun _ => hu hi, fun _ => ht hi⟩
    · simpa [hi] using (show i ∈ T \ S ↔ i ∈ V \ S by rw [hv])
  unfold estimator remaining
  simp only [pinned, ite_mul, zero_mul]
  rw [← sum_filter, sum_image hinj]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨ht, hs⟩ := mem_filter.mp hT
  have hsub : T \ S ⊆ E := sdiff_subset.trans (hF T ht)
  have hswap := count_reads E w (hits A (reps E y) S) (T \ S) x y
    (fun i hi => hxy i (mem_sdiff.mpr ⟨hsub hi, (mem_sdiff.mp hi).2⟩))
  rw [hswap, count_eq hsub]
  have hhit : hits (hits A (reps E y) S) (reps E y) (T \ S) = hits A (reps E y) T := by
    ext j
    simp only [hits, mem_filter]
    constructor
    · rintro ⟨⟨hj, hu⟩, hv⟩
      refine ⟨hj, fun i hi => ?_⟩
      by_cases h : i ∈ S
      · exact hu i h
      · exact hv i (mem_sdiff.mpr ⟨hi, h⟩)
    · rintro ⟨hj, hu⟩
      exact ⟨⟨hj, fun i hi => hu i (hs hi)⟩, fun i hi => hu i (sdiff_subset hi)⟩
  rw [row, row, hhit]

theorem empty_estimator_eq (hF : ∀ T ∈ F, T ⊆ E)
    (A : Finset ℕ) (w : ℝ) (x : State E) :
    estimator F (row A (reps E x)) (sampleRate w) ∅ (picked E x) =
      ∑ T ∈ F, count E w A T x := by
  unfold estimator
  refine sum_congr rfl fun T hT => ?_
  simp [pinned, count_eq (hF T hT)]

end NullModel

end PrimeCover.Sampling
