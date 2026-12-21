/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusTransfer
public import PrimeCover.NullModelMarks

@[expose] public section

/-! # Marked primes in the large-modulus range

The Bernoulli law here is not conditioned on passing the sample size cap.
The sieve is only used for valid outcomes. The pinned statistic has no
restrictions on the small-prime discrepancy.
-/
noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus
open Sampling NullModel
open scoped Classical

variable {T B E S U I : Finset ℕ} {F : Finset (Finset ℕ)} {N : ℕ}
  {w ε v A M r : ℝ}

theorem event_fubini (P E : Finset ℕ) (w : ℝ) (G : ℕ → Finset ℕ → Prop) :
    (∑ p ∈ P, eventMass E (sampleRate w) (G p)) =
      ∑ I ∈ E.powerset, mass E (sampleRate w) I * ((P.filter fun p => G p I).card : ℝ) := by
  unfold eventMass
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem mean_event (U E : Finset ℕ) (w : ℝ) (G : (ℕ → ℕ) → Finset ℕ → Prop) :
    mean U (fun x => eventMass E (sampleRate w) (G x)) =
      ∑ I ∈ E.powerset, mass E (sampleRate w) I *
        mean U (fun x => if G x I then 1 else 0) := by
  unfold mean eventMass
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun I _ => ?_
  simp only [div_eq_mul_inv, ← mul_assoc, mul_sum, mul_ite, mul_one, mul_zero]

theorem mean_alarm (hU : ∀ i ∈ B ∪ E, i.Prime) (hd : Disjoint B E)
    (hF : ∀ T ∈ F, T ⊆ E)
    (hr : mean B (fun x => mean E (alarm E F S (positions B N x) N w ε v)) ≤ r) :
    mean (B ∪ E) (fun x => eventMass E (sampleRate w) (test B F S N w ε v x)) ≤ r := by
  rw [mean_refresh hU (subset_union_right (s₁ := B) (s₂ := E))]
  have hloc (x y : ℕ → ℕ) (h : ∀ i ∈ B, x i = y i) :
      positions B N x = positions B N y := by
    ext j
    simp only [positions, mem_filter]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
  refine le_trans (le_of_eq ?_) hr
  refine Eq.trans ?_ (mean_restrict hU subset_union_left
    (fun x => mean E (alarm E F S (positions B N x) N w ε v))
    (fun x y h => by rw [hloc x y h]))
  refine congrArg (mean (B ∪ E)) (funext fun x => ?_)
  refine congrArg (mean E) (funext fun b => ?_)
  let a := x
  have he : positions B N (refresh E a b) = positions B N a := by
    ext j
    simp only [positions, mem_filter]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by
      simp [refresh, disjoint_left.mp hd hi]
  have hrow (L : Finset ℕ) (T) (h : T ∈ F) :
      NullModel.row L (refresh E a b) T = NullModel.row L b T :=
    row_local L _ _ fun i hi => by simp [refresh, hF T h hi]
  have hest (L : Finset ℕ) (V I : Finset ℕ) :
      estimator F (NullModel.row L (refresh E a b)) (sampleRate w) V I =
        estimator F (NullModel.row L b) (sampleRate w) V I := by
    refine sum_congr rfl fun T h => ?_
    simp only [pinned, hrow L T h]
  unfold alarm
  refine congrArg (eventMass E (sampleRate w)) (funext fun I => ?_)
  unfold test signal
  rw [he, hest, hest]

namespace Bin
variable (d : Bin)

def selected (B E : Finset ℕ) (F : Finset (Finset ℕ)) (S : Finset ℕ) (N : ℕ)
    (w ε v : ℝ) : Finset ℕ :=
  d.P.filter fun p => 1/2 ≤ eventMass E (sampleRate w) (test B F S N w ε v (d.input p))

theorem sample_estimate (hel : d.Eligible (B ∪ E)) (hs : d.Sieved A M) (hA : 0 ≤ A)
    (hS : S ⊆ E) (hI : I ⊆ E)
    (hM : (I.card : ℝ) ≤ w ^ (7 / 8 : ℝ) → modulusProd (B ∪ (S ∪ I)) ≤ M)
    (F : Finset (Finset ℕ)) (N : ℕ) (ε v : ℝ) :
    ((d.P.filter fun p => test B F S N w ε v (d.input p) I).card : ℝ) / d.n ≤
      16 * A * mean (B ∪ E) (fun x => if test B F S N w ε v x I then 1 else 0) +
        d.error M := by
  have ht : B ∪ (S ∪ I) ⊆ B ∪ E := union_subset_union (Subset.refl _) (union_subset hS hI)
  have hl := test_local B F S I N w ε v
  rw [mean_restrict (fun i hi => (hel i hi).1) ht (fun x => if test B F S N w ε v x I then 1 else 0)
    (fun x y h => by simp only [hl x y h])]
  by_cases h : (I.card : ℝ) ≤ w ^ (7 / 8 : ℝ)
  · exact d.local_event (fun i hi => hel i (ht hi)) hs hA (hM h) (fun x => test B F S N w ε v x I) hl
  · have hfalse (x) : ¬test B F S N w ε v x I := fun he => h he.1
    simpa [hfalse, mean] using d.error_nonneg M

/-- For a fixed pin, all actual residues are computed from a single
arithmetic input independent of the subsequently chosen sample. -/
theorem selected_bound (hel : d.Eligible (B ∪ E)) (hs : d.Sieved A M) (hA : 0 ≤ A)
    (hS : S ⊆ E) (hw : 1 ≤ w) (hE : ∀ i ∈ E, w < (i : ℝ))
    (hM : ∀ I ⊆ E, (I.card : ℝ) ≤ w ^ (7 / 8 : ℝ) → modulusProd (B ∪ (S ∪ I)) ≤ M)
    (hd : Disjoint B E) (hF : ∀ T ∈ F, T ⊆ E)
    (hr : mean B (fun x => mean E (alarm E F S (positions B N x) N w ε v)) ≤ r) :
    ((d.selected B E F S N w ε v).card : ℝ) / d.n ≤ 2 * (16 * A * r + d.error M) := by
  let G := test B F S N w ε v
  let massI := mass E (sampleRate w)
  let D := d.selected B E F S N w ε v
  have hρ : ∀ i ∈ E, 0 ≤ sampleRate w i ∧ sampleRate w i ≤ 1 :=
    fun i hi => ⟨(sampleRate_pos hw (hE i hi)).le, sampleRate_le_one hw (hE i hi)⟩
  have hl : (D.card : ℝ) * (1/2) ≤
      ∑ p ∈ d.P, eventMass E (sampleRate w) (G (d.input p)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum (s := D) (g := fun p => eventMass E (sampleRate w) (G (d.input p)))
      (fun p hp => (mem_filter.mp hp).2)) ?_
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro p _ _
    exact sum_nonneg fun I hi => ite_nonneg (mass_nonneg (mem_powerset.mp hi) hρ) le_rfl
  have hi : (D.card : ℝ) * (1/2) / d.n ≤ 16 * A * r + d.error M := by
    refine (div_le_div_of_nonneg_right hl d.n_pos.le).trans ?_
    rw [event_fubini]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
      (mean_alarm (fun i hi => (hel i hi).1) hd hF hr) (by positivity : 0 ≤ 16 * A)) le_rfl)
    rw [mean_event, div_eq_mul_inv, sum_mul]
    have hsum : d.error M = ∑ I ∈ E.powerset, massI I * d.error M := by
      rw [← sum_mul, mass_total, one_mul]
    rw [hsum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun I hI => ?_
    have hi := mem_powerset.mp hI
    have hh := mul_le_mul_of_nonneg_left
      (d.sample_estimate hel hs hA hS hi (hM I hi) F N ε v) (mass_nonneg hi hρ)
    unfold massI
    simpa only [G, mul_add, mul_assoc, div_eq_mul_inv, mul_left_comm, mul_comm] using hh
  change (D.card : ℝ) / d.n ≤ _
  rw [div_eq_mul_inv, mul_right_comm] at hi
  rw [div_eq_mul_inv]
  linarith only [hi]

end Bin
end PrimeCover.LargeModulus
