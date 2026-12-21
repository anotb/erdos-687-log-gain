/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusComparison
public import PrimeCover.LargeModulusScale

@[expose] public section

/-! # From sparse comparison to marked primes at a fixed pin

The comparison measure may depend on the valid sample I. No conditions
are imposed on invalid samples. Neither the total mass of the measure
nor the small-prime mask is assumed to equal its reference value.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open NullModel LargeModulus

variable {B E S I : Finset ℕ} {N h m : ℕ} {F : Finset (Finset ℕ)}
  {z ε ζ A : ℝ} {d : Bin}

def fraction (d : Bin) (B : Finset ℕ) (F : Finset (Finset ℕ)) (S I : Finset ℕ)
    (N : ℕ) (z ε : ℝ) : ℝ :=
  ((d.P.filter fun p => test B F S N (w z) ε (V₀ z) (d.input p) I).card : ℝ) / d.n

def basicEvent (B : Finset ℕ) (F : Finset (Finset ℕ)) (I : Finset ℕ)
    (N : ℕ) (z ε : ℝ) (x : Classes) : Prop :=
  ε * (N * V₀ z) / 2 < |basicValue B N F (w z) I x.1 x.2 - N * V₀ z * reciprocalSum F|

def pinEvent (F : Finset (Finset ℕ)) (S I : Finset ℕ)
    (N : ℕ) (z ε : ℝ) (x : Classes) : Prop :=
  pinLevel N S z ε < pinValue S N F (w z) I x.2

def BasicInput (d : Bin) (B E : Finset ℕ) (F : Finset (Finset ℕ))
    (N m : ℕ) (z ε ζ A : ℝ) : Prop :=
  ∀ I ⊆ E, (I.card:ℝ) ≤ w z ^ (7/8:ℝ) → ∃ ν : Law,
    fraction d B F ∅ I N z ε ≤ A * ν.prob (basicEvent B F I N z ε) ∧
    BasicOK B E I N m ζ ν

def PinInput (d : Bin) (B E : Finset ℕ) (F : Finset (Finset ℕ)) (S : Finset ℕ)
    (N m h : ℕ) (z ε A : ℝ) : Prop :=
  ∀ I ⊆ E, (I.card:ℝ) ≤ w z ^ (7/8:ℝ) → ∃ ν : Law,
    fraction d B F S I N z ε ≤ A * ν.prob (pinEvent F S I N z ε) ∧
    PinOK E S I N m h ν

theorem selected_le (hw : 1 ≤ w z) (hE : ∀ i ∈ E, w z < (i:ℝ))
    (f : Finset ℕ → ℝ) (hf : ∀ I ⊆ E, 0 ≤ f I)
    (hgood : ∀ I ⊆ E, (I.card:ℝ) ≤ w z ^ (7/8:ℝ) →
      fraction d B F S I N z ε ≤ f I) :
    ((d.selected B E F S N (w z) ε (V₀ z)).card : ℝ) / d.n ≤
      2 * ∑ I ∈ E.powerset, mass E (sampleRate (w z)) I * f I := by
  let G := test B F S N (w z) ε (V₀ z)
  let D := d.selected B E F S N (w z) ε (V₀ z)
  have hρ : ∀ i ∈ E, 0 ≤ sampleRate (w z) i ∧ sampleRate (w z) i ≤ 1 :=
    fun i hi => ⟨(sampleRate_pos hw (hE i hi)).le, sampleRate_le_one hw (hE i hi)⟩
  have hl : (D.card : ℝ) * (1/2) ≤
      ∑ p ∈ d.P, eventMass E (sampleRate (w z)) (G (d.input p)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum (s := D)
      (g := fun p => eventMass E (sampleRate (w z)) (G (d.input p)))
      (fun p hp => (mem_filter.mp hp).2)) ?_
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro p _ _
    exact sum_nonneg fun I hi => ite_nonneg (mass_nonneg (mem_powerset.mp hi) hρ) le_rfl
  have hle (I : Finset ℕ) (hi : I ⊆ E) : fraction d B F S I N z ε ≤ f I := by
    by_cases h : (I.card:ℝ) ≤ w z ^ (7/8:ℝ)
    · exact hgood I hi h
    · have he (x) : ¬test B F S N (w z) ε (V₀ z) x I := fun hh => h hh.1
      simpa [fraction, he] using hf I hi
  have hi : (D.card : ℝ) * (1/2) / d.n ≤
      ∑ I ∈ E.powerset, mass E (sampleRate (w z)) I * f I := by
    refine (div_le_div_of_nonneg_right hl d.n_pos.le).trans ?_
    rw [event_fubini, div_eq_mul_inv, sum_mul]
    refine sum_le_sum fun I hI => ?_
    rw [mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hle I (mem_powerset.mp hI))
      (mass_nonneg (mem_powerset.mp hI) hρ)
  change (D.card : ℝ) / d.n ≤ _
  rw [div_eq_mul_inv, mul_right_comm] at hi
  rw [div_eq_mul_inv]
  linarith only [hi]

theorem basic_selected (hw : 1 ≤ w z) (hE : ∀ i ∈ E, w z < (i:ℝ))
    (hp : ∀ i ∈ E, i.Prime) (hb : ∀ i ∈ B, i.Prime)
    (hN : 0 < N) (hε : 0 < ε) (hζ : 0 ≤ ζ) (hA : 0 ≤ A)
    (hm : ∀ T ∈ F, T.card ≤ m) (hi : BasicInput d B E F N m z ε ζ A) :
    ((d.selected B E F ∅ N (w z) ε (V₀ z)).card : ℝ) / d.n ≤
    2 * A * ((1 + 2*ζ) * joint B E (w z) (fun I a b =>
      (basicValue B N F (w z) I a b - N * V₀ z * reciprocalSum F)^2) +
        8 * ζ * (N * V₀ z * reciprocalSum F)^2) / (ε * (N * V₀ z) / 2)^2 := by
  let u := N * V₀ z * reciprocalSum F
  let t := ε * (N * V₀ z) / 2
  let g := fun I => mean B fun a => mean E fun b => (basicValue B N F (w z) I a b - u)^2
  have hv := V₀_pos z
  have hr : 0 ≤ reciprocalSum F := sum_nonneg fun _ _ => by positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have ht : 0 < t := by unfold t; positivity
  refine (selected_le hw hE (fun I => A * (((1 + 2*ζ) * g I + 8 * ζ * u^2) / t^2))
    ?_ ?_).trans_eq ?_
  · intro I _
    have hg : 0 ≤ g I := (Law.uniform B E).nonneg
      (f := fun x => (basicValue B N F (w z) I x.1 x.2 - u)^2) fun _ => sq_nonneg _
    positivity
  · intro I hI hvalid
    obtain ⟨ν,hle,hc⟩ := hi I hI hvalid
    exact hle.trans (mul_le_mul_of_nonneg_left
      (hc.tail hb hp (zero_le_one.trans hw) hζ hu hm ht) hA)
  · change _ = 2*A * ((1+2*ζ) * (∑ I ∈ E.powerset, mass E (sampleRate (w z)) I * g I)
      + 8*ζ*u^2) / t^2
    let p := mass E (sampleRate (w z))
    have he (I : Finset ℕ) :
        p I * (A * (((1+2*ζ) * g I + 8*ζ*u^2) / t^2)) =
        (A * (1+2*ζ) / t^2) * (p I * g I) + p I * (A * 8*ζ*u^2 / t^2) := by ring
    simp_rw [show mass E (sampleRate (w z)) = p by rfl, he]
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, show ∑ I ∈ E.powerset, p I = 1 from mass_total _ _]
    ring

theorem pinned_selected (hw : 1 ≤ w z) (hE : ∀ i ∈ E, w z < (i:ℝ))
    (hp : ∀ i ∈ S, i.Prime)
    (hN : 0 < N) (hε : 0 < ε) (hA : 0 ≤ A)
    (hm : ∀ T ∈ F, T.card ≤ m) (hi : PinInput d B E F S N m h z ε A) :
    ((d.selected B E F S N (w z) ε (V₀ z)).card : ℝ) / d.n ≤
    4 * A * ((∑ I ∈ E.powerset, mass E (sampleRate (w z)) I * mean E
      (fun b => (pinValue S N F (w z) I b)^h)) / (pinLevel N S z ε)^h) := by
  let g := fun I => mean E fun b => (pinValue S N F (w z) I b)^h
  let t := pinLevel N S z ε
  have ht : 0 < t := pinLevel_pos hw hε hN hp
  refine (selected_le hw hE (fun I => A * (2 * g I / t^h)) ?_ ?_).trans_eq ?_
  · intro I _
    have hg : 0 ≤ g I := by
      refine div_nonneg (sum_nonneg fun a _ => pow_nonneg ?_ _) (by unfold modulusProd; positivity)
      rw [← value_pin N F S I _ (0,extend E a)]
      exact value_nonneg (zero_le_one.trans hw) _
    positivity
  · intro I hI hvalid
    obtain ⟨ν,hle,hc⟩ := hi I hI hvalid
    exact hle.trans (mul_le_mul_of_nonneg_left (hc.tail (zero_le_one.trans hw) hm ht) hA)
  · change _ = 4 * A * ((∑ I ∈ E.powerset, mass E (sampleRate (w z)) I * g I) / t^h)
    have he (I : Finset ℕ) : mass E (sampleRate (w z)) I * (A * (2 * g I / t^h)) =
        (A * 2 / t^h) * (mass E (sampleRate (w z)) I * g I) := by ring
    simp_rw [he]
    rw [← mul_sum]
    ring

end SmallModulus

end PrimeCover.Sampling
