/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.InverseFailure
public import Upstream.InverseCard
public import Upstream.InverseBudget
public import Upstream.WindowGeometry
public import Upstream.PolynomialReduction
public import Upstream.PrunedLists
public import PrimeCover.InverseSlopes

@[expose] public section

/-! # The inverse estimate on the original full boxes

The horizontal sample and all its refinements use a common rational
list. The basic test uses a fixed positive density. For the other
tests we take the inverse polynomial density w ^ (-(K+10)).
-/
noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosCofactorChoices ErdosInverseCells ErdosInverseBoxHeight ErdosInversePrimeBin
open LogarithmicBinScale LogarithmicBinPartition
open ErdosInverseAlignment ErdosInverseStructured
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Boxes LargeModulus
open ErdosPrimitiveIntercept
variable {K F p q : ℕ} {a z ξ α C c ε : ℝ} {f : ℕ → ℕ} {U : Box}
  {W : Window K a z ξ α f U}


open Interior

def baseCapacity (σ : ℝ) := 2/((σ/64)/4)^2 + 1

theorem pin_capacity {u : ℝ} (K : ℕ) (hu : 131073 ≤ u) :
    baseCapacity (1/u^(K+10)) ≤ u^pinPower K := by
  have hp : 0 < u := by linarith
  have hh : 1 ≤ (u^(K+10))^2 := one_le_pow₀ (one_le_pow₀ (by linarith))
  unfold baseCapacity pinPower
  rw [pow_succ u (2*(K+10)),mul_comm 2 (K+10),pow_mul]
  rw [show 2/((1/u^(K+10)/64)/4)^2 = 131072*(u^(K+10))^2 by field_simp; ring]
  linarith only [hh,mul_le_mul_of_nonneg_left hu (sq_nonneg (u^(K+10)))]

set_option maxHeartbeats 1100000 in
theorem inverse_at_width (K : ℕ) {σ : ℝ} (hK : 12 * (9:ℝ)^a + 4 ≤ K)
    (hC : 0 ≤ C) (hα : 0 < α) (hx : 0 < ξ) (hx1 : ξ ≤ 1)
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∀ᶠ z : ℝ in atTop, w z < z → ∀ {f : ℕ → ℕ} {U : Box}
      (W : Window K a z ξ α f U), Geometry W C →
      ∃ L J : RationalList, W.Inverse ε σ (baseCapacity σ) L J := by
  let M := K+10
  let G := slopePower M
  filter_upwards [Window.eventual_slopes input_sieve K G hK hα hx hx1 hε,
    eventual_scarce K G hC hα hx hx1, eventual_failure K G hC hx hx1,
    eventual_card K hC hα hx hx1, eventual_payment M hα hx,
    tendsto_w_atTop.eventually_ge_atTop 131073, tendsto_w_atTop.eventually_ge_atTop (1/σ),
    eventually_gt_atTop (1:ℝ)]
    with z hs hr hf hcard hpay hw hσw hz
  intro hwz f U W g
  have hR := (Real.rpow_pos_of_pos (zero_lt_one.trans hz) α).trans_le W.lower
  have hw1 : 1 ≤ w z := by linarith
  have hwp : 0 < w z := zero_lt_one.trans_le hw1
  let ρ := 1/w z^M
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρσ : ρ ≤ σ := by
    apply (div_le_iff₀ (by positivity : 0 < w z ^ M)).mpr
    have hle : w z ≤ w z ^ M := le_self_pow₀ hw1 (show M ≠ 0 by unfold M; omega)
    linarith only [mul_le_mul_of_nonneg_right (hσw.trans hle) hσ.le, one_div_mul_cancel hσ.ne']
  have hi (d : ℝ) (hd : ρ ≤ d) (hd' : d ≤ 1) :
      ((candidates W (d/64)).card:ℝ) ≤ baseCapacity d ∧
      ∀ (j : TestIndex K) (S : Finset ℕ),
        weighted W.P W.Q (badPairs W (d/64) ε j S) ≤ d * volume U := by
    have hc : 0 < d/64 := by linarith
    have hh : 1 ≤ 64*(d/64)*w z ^ M := by
      rw [show 64*(d/64) = d by ring]
      exact (div_le_iff₀ (by positivity : 0 < w z ^ M)).mp hd
    obtain ⟨hcr,hthin,hZ,hpop⟩ := hpay W.R W.P.card (d/64) W.lower g.upper W.population hh
    have ha := hr W g (d/64) hc (by linarith) hcr hthin
    have hb := hf W g hwz hR ε (d/64) hc hZ ha (hs W)
    rw [show 64*(d/64) = d by ring] at hb
    exact ⟨hcard W g (d/64) hc hpop,hb⟩
  obtain ⟨hl,hb⟩ := hi σ hρσ hσ'.le
  obtain ⟨hj,ht⟩ := hi ρ le_rfl (hρσ.trans hσ'.le)
  refine ⟨_,_,hl,hj.trans (pin_capacity K hw),?_,?_⟩
  · intro v hv
    rcases mem_union.mp hv with h|h
    all_goals exact supported_candidate (W_pos W g).le hR.le h
  · intro j S _
    unfold selectedList loss
    split
    · exact hb j S
    · exact ht j S

theorem inverse_lists : InverseLists := by
  intro a ha
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (3*(a+12)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (12*(9:ℝ)^a+4)] with K hK hK'
  intro δ σ hδ hσ hσ' D α hD hα _
  obtain ⟨x,hx,hw⟩ := eventual_window ha hK hD hα
  refine ⟨baseCapacity σ,by unfold baseCapacity; positivity,min x 1,lt_min hx zero_lt_one,?_⟩
  intro ξ hξ hξ'
  obtain ⟨hx',hξ1⟩ := le_min_iff.mp hξ'
  filter_upwards [hw ξ hξ hx',inverse_at_width K hK' (zero_le_one.trans hD)
    (half_pos hα) hξ hξ1 hδ hσ hσ'] with z hh hi
  intro hz ht hlo f U hU
  obtain ⟨W,g⟩ := hh hz ht hlo f U hU
  exact ⟨W,hi ht W g⟩

theorem cuts_of_small (h : SmallArithmetic) {c : ℝ} (hc : 0 < c) :
    CutEstimates c :=
  cuts_of_polynomial (polynomial_of_inverse inverse_lists h) hc

end PrimeCover.SieveTree.Frozen.Source

namespace PrimeCover
open SieveTree.Frozen.Source
theorem main_of_small (h : SmallArithmetic) : Main :=
  main_of_polynomial (polynomial_of_inverse inverse_lists h)
end PrimeCover
