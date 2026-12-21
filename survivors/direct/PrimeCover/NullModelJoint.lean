/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelPositions

@[expose] public section

/-! # Joint comparison on both sets of primes

The assignment of the small classes precedes the independent large
classes. The family and the interval are fixed throughout. We record
also a change of order formula for arbitrary real-valued observables.
-/

open Finset Filter
noncomputable section
namespace PrimeCover.Sampling
namespace NullModel
open scoped Classical
open SieveTree LargeModulus

variable {E B S : Finset ℕ} {z ε : ℝ} {N K : ℕ} {F : Finset (Finset ℕ)}

theorem mean_le {G : (ℕ → ℕ) → ℝ} {L : ℝ} (hp : ∀ i ∈ E, i.Prime)
    (hG : ∀ a ∈ draws E, G (extend E a) ≤ L) :
    mean E G ≤ L := by
  rw [mean, div_le_iff₀ (modulus_pos hp), mul_comm L, ← draws_card, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum hG

theorem mean_const (hp : ∀ i ∈ E, i.Prime) (L : ℝ) :
    mean E (fun _ => L) = L := by
  rw [mean, sum_const, nsmul_eq_mul, draws_card, mul_div_cancel_left₀ _ (modulus_pos hp).ne']

theorem mean_mono (E : Finset ℕ) {G H : (ℕ → ℕ) → ℝ}
    (h : ∀ a ∈ draws E, G (extend E a) ≤ H (extend E a)) : mean E G ≤ mean E H :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by unfold modulusProd; positivity)

theorem mean_exception (hp : ∀ i ∈ E, i.Prime)
    (D : (ℕ → ℕ) → Prop) (G : (ℕ → ℕ) → ℝ) {L R : ℝ} (hL : 0 ≤ L)
    (hG : ∀ a ∈ draws E, G (extend E a) ≤ R)
    (hgood : ∀ a ∈ draws E, ¬D (extend E a) → G (extend E a) ≤ L) :
    mean E G ≤ L + ((draws E).filter fun a => D (extend E a)).card / modulusProd E * R := by
  calc
    _ ≤ mean E (fun a => L + if D a then R else 0) := by
      refine mean_mono E fun a ha => ?_
      by_cases h : D (extend E a)
      · exact (hG a ha).trans (by simp [h, hL])
      · simpa [h] using hgood a ha h
    _ = _ := by
      rw [mean, sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
        add_div, draws_card, mul_div_cancel_left₀ _ (modulus_pos hp).ne']
      ring

def joint (B E : Finset ℕ) (w : ℝ)
    (G : Finset ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℝ) : ℝ :=
  ∑ I ∈ E.powerset, mass E (sampleRate w) I * mean B (fun b => mean E (G I b))

theorem average_function (E : Finset ℕ) (w : ℝ)
    (G : Finset ℕ → (ℕ → ℕ) → ℝ) :
    (∑ I ∈ E.powerset, mass E (sampleRate w) I * mean E (G I)) =
      ∑ x ∈ worlds E, density E w x * G (picked E x) (reps E x) := by
  let f := fun r : Assignment E × Finset ℕ =>
    mass E (sampleRate w) r.2 / modulusProd E * G r.2 (extend E r.1)
  calc
    _ = ∑ r ∈ draws E ×ˢ E.powerset, f r := by
      rw [sum_product, sum_comm]
      refine sum_congr rfl fun I _ => ?_
      simp only [mean, f, ← mul_sum]
      ring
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

theorem joint_eq (B E : Finset ℕ) (w : ℝ)
    (G : Finset ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℝ) :
    joint B E w G = mean B (fun b =>
      ∑ x ∈ worlds E, density E w x * G (picked E x) b (reps E x)) := by
  have h (b : ℕ → ℕ) := average_function E w (fun I => G I b)
  simp_rw [← h]
  unfold joint
  conv_rhs => rw [mean, sum_comm, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun I _ => ?_
  rw [mean, ← mul_sum]
  ring

/-- Uniform comparison with the small-prime count averaged out. The
mark may use a different pin for each pair of assignments. -/
theorem joint_rare (hs : Interior.InputSieve) (K M : ℕ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ {E : Finset ℕ} {N : ℕ} {F : Finset (Finset ℕ)},
    w z ≤ N →
    (∀ i ∈ E, i.Prime ∧ w z < (i : ℝ) ∧ (i : ℝ) ≤ w z ^ (K + 1)) →
    (∀ T ∈ F, T ⊆ E) → (∀ T ∈ F, T.card ≤ K+1) →
    (∀ T ∈ F, ∀ U ⊆ T, modulusProd U ≤ N * w z ^ ((U.card : ℝ) / 4)) →
      mean (small (w z)) (fun a => mean E (fun b =>
        if IsMarked E F z ε (N * V₀ z)
          (rowCount (positions (small (w z)) N a) b) (rowCount (range N) b)
        then 1 else 0)) ≤ 1 / w z ^ M := by
  filter_upwards [eventual_positions hs K (M+1) hε, eventual_rare K (M+1) hε,
    tendsto_w_atTop.eventually (eventually_ge_atTop 2)] with z hpos hr hw
  intro E N F hN hE hF hm henv
  have hw₀ : 0 < w z := by linarith
  have hn : 0 < N := Nat.cast_pos.mp (hw₀.trans_le hN)
  let D := fun a => ε / 4 * (N * V₀ z) <
    |(((positions (small (w z)) N a).card:ℝ) - N * V₀ z) * reciprocalSum F|
  have hp : ∀ i ∈ small (w z), i.Prime := fun i hi => (mem_filter.mp hi).2
  refine (mean_exception hp D _ (R := 1)
    (show 0 ≤ 1 / w z ^ (M+1) by positivity) ?_ ?_).trans ?_
  · intro a _
    refine mean_le (fun i hi => (hE i hi).1) ?_
    intro b _
    split <;> norm_num
  · intro a _ hg
    rw [mean, sum_boole]
    exact hr hn hE (filter_subset _ _) hF hm henv (le_of_not_gt hg)
  · rw [mul_one]
    refine (add_le_add le_rfl (hpos hN hE hF)).trans ?_
    rw [pow_succ, ← add_div]
    field_simp
    norm_num
    exact hw

end NullModel

end PrimeCover.Sampling
