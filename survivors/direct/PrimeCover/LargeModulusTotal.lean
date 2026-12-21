/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusBoxBound

@[expose] public section

/-! # Total harmonic loss away from short rational witnesses

Sum first over the observed pins, then over all depths and endpoints.
The two full-box lists are never chosen separately for different pins.
-/
noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus
open Sampling SieveTree SieveTree.Frozen SieveTree.Boxes
open scoped Classical
namespace Window

variable {K : ℕ} {a z ξ α ε σ β C B₀ : ℝ} {f : ℕ → ℕ} {U : Box}
  {W : Window K a z ξ α f U} {L J : RationalList}

def testCost (K : ℕ) (z σ β : ℝ) (L J : RationalList) (S : Finset ℕ) : ℝ :=
  loss z σ (K+10) S + 2 * ((selectedList L J S).card : ℝ) * loss z β (transferPower K) S

theorem pin_sum (hz : LargeAt K z) (hσ : 0 < σ) (hβ : 0 < β)
    (hi : W.Inverse ε σ B₀ L J) :
    (∑ S ∈ allPins z K, testCost K z σ β L J S) ≤ σ + 2 * B₀ * β + 3 / w z ^ 8 := by
  have hw := zero_lt_one.trans hz.one_lt_w
  have hB := le_trans (Nat.cast_nonneg _) hi.basic
  let g := fun S : Finset ℕ => if S = ∅ then σ + 2 * B₀ * β else 0
  have h (S : Finset ℕ) (_ : S ∈ allPins z K) :
      testCost K z σ β L J S ≤ g S + 3 / w z ^ (K+10) := by
    by_cases he : S = ∅
    · simpa only [testCost,selectedList,loss,g,ite_eq_left he] using
        (le_trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi.basic zero_le_two) hβ.le))
          (le_add_of_nonneg_right (by positivity : 0 ≤ 3 / w z ^ (K+10))) :
            σ + 2 * L.card * β ≤ σ + 2 * B₀ * β + 3 / w z ^ (K+10))
    · simp only [testCost,selectedList,loss,g,ite_eq_right he,zero_add]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi.pinned zero_le_two) (by positivity))).trans_eq ?_
      rw [transferPower, pow_add (w z) (pinPower K)]
      field_simp
      ring
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  apply add_le_add
  · unfold g
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  · refine (mul_le_mul_of_nonneg_right (allPins_card hz) (by positivity)).trans_eq ?_
    rw [show K+10 = K+2+8 by omega, pow_add (w z) (K+2)]
    field_simp

def budget (K : ℕ) (z σ B₀ β : ℝ) : ℝ :=
  2 * ((K : ℝ) + 2) * (σ + 2 * B₀ * β + 3 / w z ^ 8)

theorem total_soft (hz : LargeAt K z) (hR : 0 < W.R) (hξ : ξ ≤ 1)
    (hσ : 0 < σ) (hβ : 0 < β)
    (hi : W.Inverse ε σ B₀ L J) (hp : W.pointwise ε C β) :
    volume (U.filter fun ps => Boxes.signal K a z ε ξ f ps ∧ ¬hard a z C f (L ∪ J) ps)
      ≤ budget K z σ B₀ β * volume U := by
  let E := fun (j : TestIndex K) (S : Finset ℕ) p q =>
    W.marked ε j S p q ∧ ¬hard a z C f (L ∪ J) (W.word p q)
  let Y := fun (j : TestIndex K) p q => ∃ S ∈ allPins z K, E j S p q
  have hc (j : TestIndex K) (_ : j ∈ (univ : Finset (TestIndex K))) :
      weighted W.P W.Q (Y j) ≤ (σ + 2 * B₀ * β + 3 / w z ^ 8) * volume U := by
    refine (weighted_cover (allPins z K) (E j) (fun _ _ _ _ h => h)).trans ?_
    refine (sum_le_sum (test_bound hz.one_lt_w hz hR hξ hβ hi hp j)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (pin_sum hz hσ hβ hi) (volume_nonneg _)
  rw [weighted_volume W.rect]
  refine (weighted_cover univ Y ?_).trans ((sum_le_sum hc).trans_eq ?_)
  · intro p h q hq he
    obtain ⟨j,S,hS,hm⟩ := W.signal_mark hz h hq he.1
    exact ⟨j,mem_univ _,S,hS,hm,he.2⟩
  · rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    push_cast
    unfold budget
    ring

theorem eventual_budget (K : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ B₀ : ℝ, 0 < B₀ →
      ∃ β : ℝ, 0 < β ∧ ∀ᶠ z : ℝ in atTop, budget K z σ B₀ β ≤ θ := by
  let n := 2 * ((K : ℝ) + 2)
  have hn : 0 < n := by unfold n; positivity
  let σ := min (1/2) (θ / (3*n))
  have hσ : 0 < σ := lt_min (by norm_num) (by positivity)
  refine ⟨σ,hσ,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  intro B₀ hB
  let β := σ / (2 * B₀)
  refine ⟨β,by unfold β; positivity,?_⟩
  filter_upwards [tendsto_w_atTop.eventually_ge_atTop (3/σ),eventually_LargeAt K] with z hw hz
  have h1 := (div_le_iff₀ hσ).mp (hw.trans
    (le_self_pow₀ hz.one_lt_w.le (by decide : 8 ≠ 0)))
  have h2 : 3 / w z ^ 8 ≤ σ := (div_le_iff₀ (pow_pos (zero_lt_one.trans hz.one_lt_w) _)).mpr
    (by linarith)
  have h3 := (le_div_iff₀ (by positivity : 0 < 3*n)).mp (show σ ≤ θ / (3*n) from min_le_right _ _)
  change n * _ ≤ _
  rw [show 2 * B₀ * β = σ from mul_div_cancel₀ _ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h2 hn.le,h3]

theorem eventual_length (K : ℕ) (B₀ : ℝ) :
    ∀ᶠ z : ℝ in atTop, ∀ L J : RationalList, (L.card : ℝ) ≤ B₀ →
      (J.card : ℝ) ≤ w z ^ pinPower K →
      ((L ∪ J).card : ℝ) ≤ w z ^ ((pinPower K : ℝ) + 1) := by
  filter_upwards [tendsto_w_atTop.eventually_ge_atTop B₀,
    tendsto_w_atTop.eventually_ge_atTop 2] with z hb hw
  intro L J hl hj
  have hw' : 1 ≤ w z := by linarith
  have hn : pinPower K ≠ 0 := by unfold pinPower; omega
  have hc := hb.trans (le_self_pow₀ hw' hn)
  rw [Real.rpow_add (zero_lt_one.trans_le hw'),Real.rpow_natCast,Real.rpow_one]
  refine (Nat.cast_le.mpr (card_union_le L J)).trans ?_
  rw [Nat.cast_add]
  nlinarith only [hl,hj,hc,mul_le_mul_of_nonneg_right hw (pow_nonneg (zero_le_one.trans hw') (pinPower K))]

end Window
end PrimeCover.LargeModulus
