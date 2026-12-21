/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.InverseWeight

@[expose] public section

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosCofactorChoices ErdosInverseCells ErdosInverseBoxHeight ErdosInversePrimeBin
open LogarithmicBinScale LogarithmicBinPartition
open ErdosInverseAlignment ErdosInverseStructured
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Boxes LargeModulus
open ErdosPrimitiveIntercept ErdosInverseEuler ErdosGeometricValueCells
variable {K F p q : ℕ} {a z ξ α C c ε : ℝ} {f : ℕ → ℕ} {U : Box}
  {W : Window K a z ξ α f U}


attribute [local instance] small_neZero

theorem W_pos (W : Window K a z ξ α f U) (h : Geometry W C) : 0 < W.V := by
  obtain ⟨q,hq⟩ := W.rect.Q_nonempty
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (W.rect.squarefree _ hq).ne_zero)
  exact hq'.trans_le ((one_le_div hq').mp (h.range _ hq).1)

set_option maxHeartbeats 1400000 in
theorem eventual_failure (K F : ℕ) (hC : 0 ≤ C) (hx : 0 < ξ) (hx1 : ξ ≤ 1) :
    ∀ᶠ z : ℝ in atTop, ∀ {a α : ℝ} {f : ℕ → ℕ} {U : Box}
      (W : Window K a z ξ α f U), Geometry W C → w z < z → 0 < W.R →
      ∀ ε c : ℝ, 0 < c → 1 ≤ c*(sourceZ z)^((1:ℝ)/4) →
      scarce W F c → W.SampleSlopes F ε →
      ∀ (j : TestIndex K) (S : Finset ℕ),
      weighted W.P W.Q (badPairs W c ε j S) ≤ (64*c) * volume U := by
  filter_upwards [cellLabel_count C (1/4) K hC (by norm_num),
    source_cofactor_cell_data C ξ (1/4) hC hx hx1 (by norm_num),
    source_B_bounds,log_pow_le_sourceZ ⌈C⌉₊ (1/4) (by norm_num),
    ErdosSourceLineBudget.source_Z_ge_two] with z hl ht hB hpow hZ
  intro a α f U W g hwz hR ε c hc hscale hscarce hs j S
  have hV := W_pos W g
  have hw : 0 < w z := (Real.exp_pos _).trans_le hB.1
  have hZ' : 0 < sourceZ z := Real.exp_pos _
  let t := (sourceZ z)^((1:ℝ)/4)
  have ht' : 0 < t := Real.rpow_pos_of_pos hZ' _
  have ht4 : t^4 = sourceZ z := by
    unfold t
    rw [← Real.rpow_mul_natCast hZ'.le]
    norm_num
  have htZ : t ≤ sourceZ z := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ sourceZ z) (by norm_num : (1:ℝ)/4 ≤ 1)
  have hratio : (1+ξ)^(C*Real.log (B z)) ≤ t := by
    apply (bin_inflation_le_power (B:=B z) hB.2.1 hC hx.le hx1).trans
    refine le_trans ?_ hpow
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (zero_le_one.trans hB.2.1) hB.2.2 hC).trans
      (Real.rpow_le_rpow_of_exponent_le (hB.2.1.trans hB.2.2) (Nat.le_ceil _))
  obtain ⟨m,hQ,hVeq,hml,hfix⟩ := g.data
  have hcount : W.V/t ≤ W.Q.card := by rw [hVeq,hQ]; exact (ht m hml).2.2.1
  let G := grid f z ξ K m
  let b := ∑ p ∈ W.P, 1/(p:ℝ)
  let E := badPairs W c ε j S
  have hb : 0 ≤ b := sum_nonneg fun _ _ => by positivity
  have hr (q : ℕ) (hq : q ∈ W.Q) : 0 < (q:ℝ) ∧ (q:ℝ) ≤ W.V ∧ W.V/(q:ℝ) ≤ t := by
    have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (W.rect.squarefree _ hq).ne_zero)
    exact ⟨hq',(one_le_div hq').mp (g.range q hq).1,(g.range q hq).2.trans hratio⟩
  have hdisc := discard_weight (Q:=W.Q) G W.V (sourceZ z) t (64*c) b
    hV hZ' ht' (by positivity) hb (hl _ hml) hcount hr (by
      change 1 ≤ c*t at hscale
      rw [← ht4]
      linarith only [mul_le_mul_of_nonneg_right hscale (show 0 ≤ t^3 by positivity),
        show 0 ≤ t^3 by positivity])
  rw [rectangle_volume W.rect]
  by_contra! hbad
  obtain ⟨i,hbig,hbad⟩ := exists_dense_retained_fiber W.Q G (W.V/sourceZ z) (64*c)
    (by positivity) (fun q => 1/(q:ℝ)*b)
    (fun q => 1/(q:ℝ)*∑ p ∈ W.P, if E p q then 1/(p:ℝ) else 0)
    (fun _ _ => by positivity) (fun q _ => by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (by positivity)
      split <;> first | exact le_rfl | positivity) hbad hdisc
  let D := labelFiber W.Q G i
  have hD : D ⊆ W.Q := labelFiber_subset _ _ _
  have he (q : ℕ) (hq : q ∈ D) (r : ℕ) (hr : r ∈ D) : G q = G r :=
    ((mem_labelFiber _ _ _ _).mp hq).2.trans ((mem_labelFiber _ _ _ _).mp hr).2.symm
  have hd (q : ℕ) (hq : q ∈ D) (r : ℕ) (hr' : r ∈ D) : (q:ℝ) ≤ 2*r := by
    have hh := (same_initial_label f _ ξ _ _ q r (congrArg Prod.fst (he q hq r hr'))).1
    have hv (s : ℕ) (hs : s ∈ D) := actual_cofactor_range hw hwz hx m s (hQ ▸ hD hs)
    apply (div_le_iff₀ (hr _ (hD hr')).1).mp
    exact (same_index_ratio (hVeq ▸ hV : 0 < cofactorScale z ξ m) hx (hv q hq).1 (hv q hq).2
      (hv r hr').1 (hv r hr').2 hh).trans (by linarith)
  have hcnt := count_at_cell hscarce hs hc (hscale.trans (mul_le_mul_of_nonneg_left htZ hc.le))
    hV.le j S D hD hbig (fun q hq r hr => hfix q (hD hq) r (hD hr) (he q hq r hr))
  have hwt := cell_fraction hR hc (P:=W.P) (fun p hp => ⟨(W.width p hp).1,
    (W.width p hp).2.trans (by nlinarith)⟩) (fun q hq => (hr q (hD hq)).1) hd E hcnt
  rw [show (64:ℝ)*c/2 = 32*c by ring] at hbad
  exact hbad.not_ge hwt

end PrimeCover.SieveTree.Frozen.Source
