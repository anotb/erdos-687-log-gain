/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusScale
public import Upstream.SmallModulusSieve
public import OAI.NumberTheory.Jacobsthal.Estimates.UniformJointModel

@[expose] public section

/-! # Absorbing the coprimality remainder by OpenAI's uniform estimate -/

open Filter OAI.Erdos970
noncomputable section
namespace PrimeCover.Sampling.SmallModulus

theorem relative_remainder_openAI : RelativeRemainder := by
  intro q hq
  obtain ⟨C,hC,h⟩ := ErdosUniformMobiusRemainder.uniform_mobius_remainder q hq
  refine ⟨C,by linarith,fun ξ hξ η hη => ?_⟩
  filter_upwards [tendsto_w_atTop.eventually (h ξ hξ 4 (by norm_num) η hη),
    (Real.tendsto_log_atTop.comp tendsto_w_atTop).eventually (eventually_ge_atTop 1)]
    with z hz hlog
  intro H Y hh hy hscale
  have hw := zero_lt_one.trans hz.1
  have hy₀ : 0 < Y := (Nat.cast_pos.mpr hh).trans_le hy
  have hphi := Nat.totient_pos.mpr hh
  refine le_trans ?_ (hz.2 H Y hh hy hscale)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog)

theorem sift_regime_openAI (K M : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, 0 < ξ → ∀ᶠ z : ℝ in atTop, SiftRegime K M C ξ ζ z :=
  sift_regime sieve_estimate_openAI relative_remainder_openAI K M hζ

end PrimeCover.Sampling.SmallModulus
