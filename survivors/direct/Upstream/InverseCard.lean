/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.InverseLines
public import OAI.NumberTheory.Jacobsthal.Estimates.LiteralSourceList

@[expose] public section

/-! # Uniform cardinality for the inverse rational lists

Use the height budget before fixing the density. The only density hypothesis
left at the cutoff is the explicit lower bound on c² times the bin population.
-/
noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosInverseBoxHeight ErdosInverseAlignment
namespace PrimeCover.SieveTree.Frozen.Source
open Boxes LargeModulus

theorem eventual_card (K : ℕ) {C ξ α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hx : 0 < ξ) (hx1 : ξ ≤ 1) :
    ∀ᶠ z : ℝ in atTop, ∀ {a : ℝ} {f : ℕ → ℕ} {U : Box}
      (W : Window K a z ξ α f U), Geometry W C → ∀ c : ℝ,
      0 < c → 2*(3/α) ≤ (c/4)^2*(W.P.card:ℝ) →
      ((candidates W c).card:ℝ) ≤ 2/(c/4)^2+1 := by
  filter_upwards [uniform_box_height C hC, source_B_bounds,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with z hh hB hlog
  intro a f U W g c hc henough
  obtain ⟨p,hp⟩ := W.rect.P_nonempty
  obtain ⟨q,hq⟩ := W.rect.Q_nonempty
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (W.rect.squarefree q hq).ne_zero)
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (W.rect.prime p hp).pos
  have hpq : (p:ℝ)*q ≤ sourceY z := by exact_mod_cast (g.length p hp q hq).1
  have hV := hq'.le.trans ((one_le_div hq').mp (g.range q hq).1)
  have hR : 0 ≤ W.R := (Real.rpow_nonneg (zero_le_one.trans hh.1.le) _).trans W.lower
  have hqz := source_cofactor_le_square hlog hp' hq'.le hpq
  have hheight := hh.2 W.V W.R (sourceB z) ξ q hV hR hB.2.1 hB.2.2
    hx.le hx1 hq' hqz (g.range q hq).2 g.upper
  have hlist := source_rational_list_bound W.P (fun p => (f p : ℤ)) (C := 3)
    hV hR hh.1 hα (by norm_num) (show 0 < c/4 by positivity)
    W.rect.prime (fun p h => W.lower.trans (W.width p h).1.le)
    (by norm_num at hheight ⊢; exact hheight) (card_pos.mpr W.rect.P_nonempty) henough
  exact (Nat.cast_le.mpr (card_image_le.trans hlist)).trans
    (Nat.ceil_lt_add_one (by positivity)).le

end PrimeCover.SieveTree.Frozen.Source
