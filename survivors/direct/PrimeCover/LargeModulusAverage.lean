/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusError
public import PrimeCover.FrozenMarks

@[expose] public section

/-! # Transfer a frozen test, with explicit small-prime exception

The comparison theorem on large primes is applied separately for each
small-prime assignment. A nonempty pin has no small-prime exception.
-/
noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus
open Sampling NullModel SieveTree SieveTree.Frozen
open scoped Classical

variable {K N m M : ℕ} {z ε A α ξ : ℝ} {S E : Finset ℕ} {F : Finset (Finset ℕ)}

def exceptionalSmall (F : Finset (Finset ℕ)) (N : ℕ) (z ε : ℝ) : ℝ :=
  (((draws (small z)).filter fun x =>
    ε / 4 * (N * V₀ z) <
      |(((positions (small z) N (extend (small z) x)).card : ℝ) - N * V₀ z) *
        reciprocalSum F|).card : ℝ) / modulusProd (small z)

theorem alarm_le_one (hw : 1 ≤ w z) (hE : ∀ i ∈ E, w z < (i : ℝ))
    (F : Finset (Finset ℕ)) (S A : Finset ℕ) (N : ℕ) (ε v : ℝ) (a : ℕ → ℕ) :
    alarm E F S A N (w z) ε v a ≤ 1 := by
  unfold alarm eventMass
  rw [← mass_total E (sampleRate (w z))]
  refine sum_le_sum fun I h => ?_
  split
  · exact le_rfl
  · exact mass_nonneg (mem_powerset.mp h) fun i hi =>
      ⟨(sampleRate_pos hw (hE i hi)).le, sampleRate_le_one hw (hE i hi)⟩

theorem averaged_alarm (K M : ℕ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ {E S : Finset ℕ} {N m : ℕ} {F : Finset (Finset ℕ)},
      Ready z K N m E F → m ≤ K + 1 → S ⊆ E →
      (S = ∅ → exceptionalSmall F N z ε ≤ 1 / w z ^ M) →
      mean (small z) (fun x =>
        mean E (alarm E F S (positions (small z) N x) N (w z) ε (V₀ z))) ≤ 2 / w z ^ M := by
  filter_upwards [eventually_LargeAt K, eventual_alarm K M hε] with z hz h
  intro E S N m F hr hm hS he
  have hw := hz.one_lt_w
  have hN : 0 < N := Nat.cast_pos.mp ((pow_pos (zero_lt_one.trans hw) 10).trans_le hr.length_min)
  have hpos := modulus_pos (small_prime (z := z))
  let t := 1 / w z ^ M
  let bad := fun x : Assignment (small z) => S = ∅ ∧
    ε / 4 * (N * V₀ z) <
      |(((positions (small z) N (extend (small z) x)).card : ℝ) - N * V₀ z) * reciprocalSum F|
  have ht : 0 ≤ t := by have hl := zero_lt_one.trans hw; unfold t; positivity
  have hb : (((draws (small z)).filter bad).card : ℝ) / modulusProd (small z) ≤ t := by
    by_cases hs : S = ∅
    · simpa only [bad, hs, true_and, exceptionalSmall] using he hs
    · simpa [bad, hs] using ht
  rw [mean]
  calc
    _ ≤ (∑ x ∈ draws (small z), (t + if bad x then 1 else 0)) / modulusProd (small z) := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) hpos.le
      by_cases hx : bad x
      · rw [ite_eq_left hx]
        refine le_trans ?_ (le_add_of_nonneg_left ht)
        rw [mean, div_le_iff₀ (modulus_pos (fun i hi => (hr.band i hi).1)), one_mul,
          ← draws_card, ← mul_one ((draws E).card : ℝ),
          ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun y _ =>
          alarm_le_one hw.le (fun i hi => (hr.band i hi).2.1) _ _ _ _ _ _ _
      · rw [ite_eq_right hx, add_zero]
        exact h hN hr.band hS (filter_subset _ _) hr.subset
          (fun _ hT => (hr.card _ hT).trans_le hm) hr.envelope
          (fun hs => le_of_not_gt fun hbad => hx ⟨hs, hbad⟩)
    _ ≤ 2 / w z ^ M := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, draws_card, sum_boole, add_div,
        mul_div_cancel_left₀ _ hpos.ne']
      refine (add_le_add le_rfl hb).trans_eq ?_
      unfold t
      ring

namespace Bin

def accepted (d : Bin) (E : Finset ℕ) (F : Finset (Finset ℕ)) (N : ℕ) (z ε : ℝ) :
    Finset ℕ :=
  (pins F).biUnion fun S => d.selected (small z) E F S N (w z) ε (V₀ z)

/-- Valid for the original Bernoulli law, even when the sampled primes
and the pinned primes overlap. -/
theorem eventual_selected (K M : ℕ) (hε : 0 < ε) (hα : 0 < α) (hξ : 0 < ξ) (hA : 0 ≤ A) :
    ∀ᶠ z : ℝ in atTop, ∀ (d : Bin) {E S : Finset ℕ} {N m : ℕ} {F : Finset (Finset ℕ)},
      z ^ α ≤ d.R → ξ ≤ d.ξ → (d.K : ℝ) ≤ 4 * scale z ^ 12 →
      d.Eligible (small z ∪ E) → d.Sieved A (scale z ^ 2) →
      Ready z K N m E F → m ≤ K + 1 → S ∈ pins F →
      (S = ∅ → exceptionalSmall F N z ε ≤ 1 / w z ^ (M + 1)) →
      ((d.selected (small z) E F S N (w z) ε (V₀ z)).card : ℝ) / d.n ≤ 1 / w z ^ M := by
  filter_upwards [eventually_LargeAt K, averaged_alarm K (M + 1) hε, observed_scale K,
    eventual_error (M + 1) hα hξ, tendsto_w_atTop.eventually_ge_atTop (64 * A + 2)]
    with z hz hav hc he hw
  intro d E S N m F hlo hwidth hK hel hs hr hm hpin hbad
  have hS := pin_subset hr.subset hpin
  have hSc : S.card ≤ K + 1 := by
    obtain ⟨T, ht, hst⟩ := mem_pins.mp hpin
    exact (card_le_card hst).trans ((hr.card T ht).trans_le hm)
  have hE := fun i hi => (hr.band i hi).2.1
  have hZ := zero_lt_one.trans hz.one_lt_w
  refine (d.selected_bound hel hs hA hS hz.one_lt_w.le hE
    (fun I hI hi => hc (fun i h => (hr.band i h).2) hS hSc hI hi)
    (small_disjoint hz.one_lt_w.le hE) hr.subset (hav hr hm hS hbad)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (he d hlo hwidth hK)) zero_le_two).trans ?_
  rw [pow_succ]
  field_simp
  linarith


/-- Union over the pins. The assignment can choose a different pin at
each prime, but it cannot choose the pin after observing the sample. -/
theorem eventual_accepted (K M : ℕ) (hε : 0 < ε) (hα : 0 < α)
    (hξ : 0 < ξ) (hA : 0 ≤ A) :
    ∀ᶠ z : ℝ in atTop, ∀ (d : Bin) {E : Finset ℕ} {N m : ℕ} {F : Finset (Finset ℕ)},
      z ^ α ≤ d.R → ξ ≤ d.ξ → (d.K : ℝ) ≤ 4 * scale z ^ 12 →
      d.Eligible (small z ∪ E) → d.Sieved A (scale z ^ 2) →
      Ready z K N m E F → m ≤ K + 1 →
      exceptionalSmall F N z ε ≤ 1 / w z ^ ((K+1)*(K+1)+M+2) →
      ((d.accepted E F N z ε).card : ℝ) / d.n ≤ 1 / w z ^ M := by
  let r := (K+1)*(K+1)
  obtain ⟨C,_,hC⟩ := product_bound K
  filter_upwards [eventual_selected K (r + M + 1) hε hα hξ hA, eventually_LargeAt K,
    hC,tendsto_w_atTop.eventually_ge_atTop C] with z hs hz hc hw
  intro d E N m F hlo hwidth hK hel hsieve hr hm hb
  have hw₀ := zero_lt_one.trans hz.one_lt_w
  have hp : ((pins F).card : ℝ) ≤ w z ^ r * w z :=
    (pins_card hz.one_lt_w hr.band hr.subset (fun i hi => (hr.card i hi).trans_le hm)).trans
      (mul_le_mul_of_nonneg_left ((hc E hr.band).trans hw) (by positivity))
  have h (S) (hS : S ∈ pins F) := hs d hlo hwidth hK hel hsieve hr hm hS (fun _ => hb)
  unfold accepted
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) d.n_pos.le).trans ?_
  rw [Nat.cast_sum, div_eq_mul_inv, sum_mul]
  have h' := sum_le_sum h
  simp only [div_eq_mul_inv, one_mul, sum_const, nsmul_eq_mul] at h'
  refine h'.trans ?_
  refine (mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr (pow_nonneg hw₀.le _))).trans_eq ?_
  rw [pow_succ, pow_add]
  field_simp

end Bin
end PrimeCover.LargeModulus
