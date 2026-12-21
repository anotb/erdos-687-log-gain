/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.InverseGeometry

@[expose] public section

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosCofactorChoices ErdosInverseCells ErdosInverseBoxHeight ErdosInversePrimeBin
open LogarithmicBinScale LogarithmicBinPartition
open ErdosInverseAlignment ErdosInverseStructured
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Boxes LargeModulus
open ErdosPrimitiveIntercept ErdosInverseEuler
variable {K F p q : ℕ} {a z ξ α C c ε : ℝ} {f : ℕ → ℕ} {U : Box}
  {W : Window K a z ξ α f U}


def slopePower (M : ℕ) := 2*M+14

theorem log_le_w_sq : ∀ᶠ z : ℝ in atTop, Real.log z ≤ w z ^ 2 := by
  filter_upwards [Real.tendsto_log_atTop.eventually (log_power 4 (β:=1) zero_lt_one),
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with z hl hz
  rw [Real.rpow_one] at hl
  have hp := Real.log_pos hz
  unfold w
  rw [div_pow,← pow_mul,le_div_iff₀ (by positivity), sq (Real.log z)]
  exact mul_le_mul_of_nonneg_left hl (by linarith)

theorem pay_slopes {L u : ℝ} {M : ℕ} (hu : 64 ≤ u) (hl : 0 < L)
    (hh : L ≤ u^2) (hc : 1 ≤ 64*c*u^M) :
    L^6 ≤ c^2*u^slopePower M := by
  have hu' : 0 < u := by linarith
  have hn : 1 ≤ c^2*u^(2*M)*u^2 := by
    have h : 1 ≤ c*u^M*u := by
      have hp : 0 < c*u^M := by linarith
      linarith [mul_le_mul_of_nonneg_left hu hp.le]
    rw [mul_comm 2 M,pow_mul,← mul_pow,← mul_pow]
    exact one_le_pow₀ h
  calc
    _ ≤ (u^2)^6 := pow_le_pow_left₀ hl.le hh _
    _ ≤ (c^2*u^(2*M)*u^2)*(u^2)^6 := le_mul_of_one_le_left (by positivity) hn
    _ = _ := by unfold slopePower; rw [pow_add]; ring

theorem pay_count {L u n R : ℝ} {M : ℕ} (hα : 0 < α) (hx : 0 < ξ)
    (hu : 0 < u) (hl : 0 < L) (hc : 1 ≤ 64*c*u^M)
    (hbig : 16 * 256^2 * (2*(3/α)) / ξ ≤ L)
    (hlo : u^(2*M)*L^2 ≤ R) (hpop : ξ*R ≤ n*(16*L)) :
    2*((3:ℝ)/α) ≤ (c/4)^2*n := by
  have hs : 1 ≤ (256*(c/4)*u^M)^2 := one_le_pow₀ (by linarith)
  have h1 : 16 * 256^2 * (2*(3/α)) ≤ L*ξ := (div_le_iff₀ hx).mp hbig
  have h2 := (mul_le_mul_of_nonneg_left hlo hx.le).trans hpop
  apply le_of_mul_le_mul_left _ hl
  calc
    _ ≤ L*(2*(3/α)) * (256*(c/4)*u^M)^2 := le_mul_of_one_le_right (by positivity) hs
    _ = (16 * 256^2 * (2*(3/α))) * (u^(2*M)*L) * (c/4)^2 / 16 := by
      rw [mul_comm 2 M, pow_mul]; ring
    _ ≤ (L*ξ) * (u^(2*M)*L) * (c/4)^2 / 16 := by gcongr
    _ = (ξ*(u^(2*M)*L^2)) * (c/4)^2 / 16 := by ring
    _ ≤ (n*(16*L)) * (c/4)^2 / 16 := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 700000 in
theorem eventual_payment (M : ℕ) (hα : 0 < α) (hx : 0 < ξ) :
    ∀ᶠ z : ℝ in atTop, ∀ R n c : ℝ, z^α ≤ R → R ≤ z^((1:ℝ)/100) →
      ξ*R/(16*Real.log R) ≤ n → 1 ≤ 64*c*w z ^ M →
      z^(α/2) ≤ c*R ∧ (Real.log z)^6 ≤ c^2*w z^slopePower M ∧
      1 ≤ c*(sourceZ z)^((1:ℝ)/4) ∧ 2*(3/α) ≤ (c/4)^2*n := by
  filter_upwards [log_le_w_sq,log_pow_le_sourceZ (M+1) (1/4) (by norm_num),
    log_power (M+1) (show 0 < α/2 by positivity),log_power (2*M+2) hα,
    tendsto_w_atTop.eventually_ge_atTop 64, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (16*256^2*(2*(3/α))/ξ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
      with z hL2 hZ hpow hpow' hw hz hhigh hll
  intro R n c hlo hhi hpop hc
  have hL := Real.log_pos hz
  have hw' : 0 < w z := by linarith
  have hwl : w z ≤ Real.log z := div_le_self hL.le
    (one_le_pow₀ (show 1 ≤ Real.log (Real.log z) from hll))
  have hR := (Real.one_lt_rpow hz hα).trans_le hlo
  have hlog := Real.log_pos hR
  have hRz : R ≤ z := by
    simpa only [Real.rpow_one] using hhi.trans
      (Real.rpow_le_rpow_of_exponent_le hz.le (by norm_num : (1:ℝ)/100 ≤ 1))
  have hn : 0 ≤ n := le_trans (by positivity) hpop
  have hsmall : 64*w z ^ M ≤ (Real.log z)^(M+1) := by
    rw [pow_succ,mul_comm (Real.log z ^ M)]
    exact mul_le_mul (hw.trans hwl) (pow_le_pow_left₀ hw'.le hwl _) (by positivity) hL.le
  have hc' : 0 < c := pos_of_mul_pos_left (show 0 < c*(64*w z ^ M) by linarith) (by positivity)
  refine ⟨?_,pay_slopes hw hL hL2 hc,?_,pay_count (R:=R) hα hx hw' hL hc hhigh ?_ ?_⟩
  · have hv : 1 ≤ c*z^(α/2) := by
      linarith only [hc,mul_le_mul_of_nonneg_left (hsmall.trans hpow) hc'.le]
    have hp := Real.rpow_pos_of_pos (zero_lt_one.trans hz) (α/2)
    calc
      _ ≤ c*z^(α/2)*z^(α/2) := le_mul_of_one_le_left hp.le hv
      _ = c*z^α := by rw [mul_assoc,← Real.rpow_add (zero_lt_one.trans hz),add_halves]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hc'.le
  · linarith only [hc,mul_le_mul_of_nonneg_left (hsmall.trans hZ) hc'.le]
  · apply le_trans _ (hpow'.trans hlo)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw'.le hwl _) (sq_nonneg _)
  · exact ((div_le_iff₀ (by positivity : 0 < 16*Real.log R)).mp hpop).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.log_le_log
      (zero_lt_one.trans hR) hRz) (by norm_num)) hn)

end PrimeCover.SieveTree.Frozen.Source
