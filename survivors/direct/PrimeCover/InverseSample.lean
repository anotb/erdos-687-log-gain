/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SampleSlopes
public import PrimeCover.NullModelPositions

@[expose] public section

/-! # One deterministic sample with many incidences and a sparse test

Average over the sample only after putting the whole set of marked pairs
on the same frozen model. Choosing this sample before the second refinement
is what makes the later slope lists simultaneously valid.
-/

noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus.Slopes
open SieveTree SieveTree.Frozen Sampling NullModel
open scoped Classical

private theorem choose_sample {α : Type} [DecidableEq α]
    {A : Finset α} (ha : A.Nonempty) (E : Finset ℕ) (ρ : ℕ → ℝ) (w : ℝ)
    (F : ℕ) (G : α → Finset ℕ → Prop) (π : Finset ℕ → ℝ)
    (hw : 48 ≤ w) (hρ : ∀ i ∈ E, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (hg : ∀ x ∈ A, 1/2 ≤ eventMass E ρ (G x))
    (hπ : ∀ I, 0 ≤ π I)
    (havg : ∑ I ∈ E.powerset, Sampling.mass E ρ I * π I ≤ 2 / w ^ (F+1)) :
    ∃ I ∈ E.powerset, A.card ≤ 4 * (A.filter fun x => G x I).card ∧
      3 * w ^ F * π I ≤ 1 := by
  let C (I : Finset ℕ) := ((A.filter fun x => G x I).card : ℝ)
  have hpos : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hw0 : 0 < w := by linarith
  have hav : (A.card:ℝ) * (1/2) ≤ ∑ I ∈ E.powerset, Sampling.mass E ρ I * C I := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum hg).trans_eq ?_
    unfold eventMass
    rw [sum_comm]
    refine sum_congr rfl fun I _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  by_contra! h
  have hcost (I : Finset ℕ) (hI : I ∈ E.powerset) :
      C I ≤ A.card * (1/4) + (A.card * (3 * w^F)) * π I := by
    by_cases hgood : A.card ≤ 4 * (A.filter fun x => G x I).card
    · have hi := h I hI hgood
      have hc : C I ≤ A.card := Nat.cast_le.mpr (card_filter_le _ _)
      rw [mul_assoc (A.card:ℝ)]
      exact hc.trans ((le_mul_of_one_le_right hpos.le hi.le).trans
        (le_add_of_nonneg_left (by positivity)))
    · have hc : 4 * C I ≤ A.card := by unfold C; exact_mod_cast le_of_not_ge hgood
      exact (show C I ≤ A.card * (1/4) by linarith).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (hπ I)))
  have hall := hav.trans (sum_le_sum fun I hI =>
    mul_le_mul_of_nonneg_left (hcost I hI) (Sampling.mass_nonneg (mem_powerset.mp hI) hρ))
  have hsum : ∑ I ∈ E.powerset, Sampling.mass E ρ I *
      (A.card * (1/4) + (A.card * (3 * w^F)) * π I) =
      A.card * (1/4) + (A.card * (3 * w^F)) *
        (∑ I ∈ E.powerset, Sampling.mass E ρ I * π I) := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, mass_total, one_mul]
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro I _
    ring
  rw [hsum] at hall
  have hsmall : (3 * w^F) * (2 / w^(F+1)) ≤ 1/8 := by
    rw [pow_succ]
    field_simp
    linarith
  have hf := hall.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left havg (show 0 ≤ (A.card:ℝ) * (3 * w^F) by positivity)))
  rw [mul_assoc (A.card:ℝ) (3*w^F)] at hf
  linarith [mul_le_mul_of_nonneg_left hsmall hpos.le]

variable {K F m N : ℕ} {z ε : ℝ} {E S : Finset ℕ} {D : Finset (Finset ℕ)}

theorem rare_test (hs : Interior.InputSieve) (K F : ℕ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ {E S : Finset ℕ} {N m : ℕ} {D : Finset (Finset ℕ)},
      Ready z K N m E D → m ≤ K+1 → S ⊆ E →
      mean (small z ∪ E) (fun x => eventMass E (sampleRate (w z))
        (test (small z) D S N (w z) ε (V₀ z) x)) ≤ 2 / w z ^ (F+1) := by
  filter_upwards [averaged_alarm K (F+1) hε, eventual_positions hs K (F+1) hε,
    eventually_LargeAt K] with z hmean hsmall hz
  intro E S N m D hr hm hS
  have hU : ∀ i ∈ small z ∪ E, i.Prime := by
    intro i hi
    exact (mem_union.mp hi).elim (small_prime i) (fun h => (hr.band i h).1)
  have hw := hz.one_lt_w.le
  have hN := (le_self_pow₀ hw (by decide : 10 ≠ 0)).trans hr.length_min
  exact mean_alarm hU (small_disjoint hw fun i h => (hr.band i h).2.1) hr.subset
    (hmean hr hm hS (fun _ => hsmall hN hr.band hr.subset))

/-- At least one fourth of the original marks survive the sample. The rare
test is measured only on the prime coordinates it reads. -/
theorem common_sample {α : Type} [DecidableEq α] {A : Finset α} (ha : A.Nonempty)
    (g : α → ℕ → ℕ)
    (hw : 48 ≤ w z) (hr : Ready z K N m E D) (hS : S ⊆ E)
    (hmark : ∀ x ∈ A, 1/2 ≤ eventMass E (sampleRate (w z))
      (test (small z) D S N (w z) ε (V₀ z) (g x)))
    (hmean : mean (small z ∪ E) (fun x => eventMass E (sampleRate (w z))
      (test (small z) D S N (w z) ε (V₀ z) x)) ≤ 2 / w z ^ (F+1)) :
    ∃ I ⊆ E, (I.card:ℝ) ≤ w z ^ (7/8:ℝ) ∧
      A.card ≤ 4 * (A.filter fun x => test (small z) D S N (w z) ε (V₀ z) (g x) I).card ∧
      3 * w z ^ F * mean (small z ∪ (S ∪ I))
        (fun x => if test (small z) D S N (w z) ε (V₀ z) x I then 1 else 0) ≤ 1 := by
  let G := test (small z) D S N (w z) ε (V₀ z)
  let π (I : Finset ℕ) := mean (small z ∪ E) (fun x => if G x I then 1 else 0)
  have hπ (I : Finset ℕ) : 0 ≤ π I :=
    div_nonneg (sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)
      (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hw1 : 1 ≤ w z := by linarith
  have hρ : ∀ i ∈ E, 0 ≤ sampleRate (w z) i ∧ sampleRate (w z) i ≤ 1 :=
    fun i hi => ⟨(sampleRate_pos hw1 (hr.band i hi).2.1).le, sampleRate_le_one hw1 (hr.band i hi).2.1⟩
  rw [mean_event] at hmean
  obtain ⟨I,hi,hcount,hsmall⟩ := choose_sample ha E (sampleRate (w z)) (w z)
    F (fun x => G (g x)) π hw hρ hmark hπ hmean
  have hI := mem_powerset.mp hi
  have hnon : (A.filter fun x => G (g x) I).Nonempty := by
    have ha' := card_pos.mpr ha
    exact card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := hnon
  refine ⟨I,hI,(mem_filter.mp hx).2.1,hcount,?_⟩
  have hU : ∀ i ∈ small z ∪ E, i.Prime := fun i hi =>
    (mem_union.mp hi).elim (small_prime i) (fun h => (hr.band i h).1)
  have hT : small z ∪ (S ∪ I) ⊆ small z ∪ E :=
    union_subset_union (Subset.refl _) (union_subset hS hI)
  have hl := test_local (small z) D S I N (w z) ε (V₀ z)
  unfold π at hsmall
  rw [mean_restrict hU hT _ (fun x y h => by simp only [G, hl x y h])] at hsmall
  exact hsmall

end PrimeCover.LargeModulus.Slopes
