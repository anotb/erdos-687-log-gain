/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusSelected
public import PrimeCover.FrozenEnvelope

@[expose] public section

/-! # Small-modulus transfer from arithmetic estimates on individual events

The required relative tolerance ζ is fixed independently of the bin
width. Only the comparison of sparse hits and avoidances and domination
of a single valid test remain as arithmetic inputs.
-/

open Finset Filter
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open NullModel LargeModulus SieveTree SieveTree.Frozen

variable {E S : Finset ℕ} {N m : ℕ} {F : Finset (Finset ℕ)}
  {z ε β ζ A : ℝ} {d : Bin}

private theorem basic_arithmetic {a C v r : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hv : 0 < v)
    (ha : a ≤ ζ * v^2) (hr : 0 ≤ r) (hrC : r ≤ C)
    (hcost : ζ ≤ β * ε^2 / (8 * A * (3 + 8 * C^2))) :
    2 * A * ((1 + 2*ζ) * a + 8 * ζ * (v * r)^2) / (ε * v / 2)^2 ≤ β := by
  rw [div_le_iff₀ (by positivity)]
  have h₁ : (1 + 2*ζ) * a ≤ 3 * (ζ * v^2) :=
    (mul_le_mul_of_nonneg_left ha (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h₂ : 8 * ζ * (v * r)^2 ≤ 8 * ζ * (v * C)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hrC hv.le) _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hcost)
    (sq_nonneg v)
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 2*A)).trans ?_
  linarith only [h₃]

def Input (d : Bin) (E : Finset ℕ) (F : Finset (Finset ℕ)) (S : Finset ℕ)
    (N K M : ℕ) (z ε ζ A : ℝ) : Prop :=
  if S = ∅ then BasicInput d (LargeModulus.small z) E F N (K+1) z ε ζ A
  else PinInput d (LargeModulus.small z) E F S N (K+1) (16*(M+1)) z ε A

theorem transfer (hs : Interior.InputSieve) (K M : ℕ)
    (hε : 0 < ε) (hβ : 0 < β) (hA : 0 < A) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧
    ∀ᶠ z : ℝ in atTop, ∀ (d : Bin) {E S : Finset ℕ} {N m : ℕ} {F : Finset (Finset ℕ)},
    Ready z K N m E F → m ≤ K + 1 → S ⊆ E → Input d E F S N K M z ε ζ A →
      ((d.selected (LargeModulus.small z) E F S N (w z) ε (V₀ z)).card : ℝ) / d.n ≤
        if S = ∅ then β else 1 / w z ^ M := by
  obtain ⟨C,hc,hC⟩ := product_bound K
  let ζ := min 1 (β * ε^2 / (8 * A * (3 + 8 * C^2)))
  have hζ : 0 < ζ := lt_min zero_lt_one (by positivity)
  have hζ' : ζ ≤ 1 := min_le_left _ _
  refine ⟨ζ,hζ,hζ',?_⟩
  filter_upwards [hC, eventually_LargeAt K, basic_second hs K hζ, pin_moment K (M+1) hε,
    tendsto_w_atTop.eventually (eventually_ge_atTop (4*A))] with z hzC hz he hp hw'
  intro d E S N m F hr hm hS hi
  have hw := hz.one_lt_w
  have hw₀ := zero_lt_one.trans hw
  have hN : w z ≤ N := (le_self_pow₀ hw.le (by decide : 10 ≠ 0)).trans hr.length_min
  have hn := Nat.cast_pos.mp (hw₀.trans_le hN)
  have hprime : ∀ i ∈ E, i.Prime := fun i hi => (hr.band i hi).1
  have hlarge : ∀ i ∈ E, w z < (i:ℝ) := fun i hi => (hr.band i hi).2.1
  have hcard : ∀ T ∈ F, T.card ≤ K+1 := fun T ht => (hr.card T ht).trans_le hm
  unfold Input at hi
  split
  next h =>
    rw [ite_eq_left h] at hi
    subst S
    have hc' := (reciprocalSum_le hr.subset).trans (hzC E hr.band)
    refine (basic_selected hw.le hlarge hprime small_prime hn hε hζ.le hA.le hcard hi).trans ?_
    exact basic_arithmetic hε hA hζ hζ' (mul_pos (hw₀.trans_le hN) (V₀_pos z))
      (he hN hr.band hr.subset hcard hr.envelope) (sum_nonneg fun _ _ => by positivity)
        hc' (min_le_right _ _)
  next h =>
    rw [ite_eq_right h] at hi
    refine (pinned_selected hw.le hlarge (fun i hh => hprime i (hS hh)) hn hε hA.le
      hcard hi).trans ?_
    refine (mul_le_mul_of_nonneg_left (hp hn hr.band hS h hr.subset hcard hr.envelope)
      (by positivity : 0 ≤ 4*A)).trans ?_
    rw [pow_succ]
    field_simp
    exact hw'

end SmallModulus

end PrimeCover.Sampling
