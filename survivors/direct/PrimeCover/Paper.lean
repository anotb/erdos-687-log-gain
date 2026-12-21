/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Consequences

@[expose] public section

/-! # The conventions in the introduction

Real cutoffs are rounded down. The supremum of the individual least
lengths agrees with the least uniform length once a witness exists. -/
noncomputable section
open Filter Asymptotics
namespace PrimeCover

def hits (n m : ℕ) : Prop :=
  ∀ u : ℤ, ∃ i : ℕ, i < m ∧ (u + i).natAbs.Coprime n

def j (n : ℕ) : ℕ := sInf {m : ℕ | hits n m}

def values (k : ℕ) : Set ℕ :=
  {l | ∃ n : ℕ, 0 < n ∧ n.primeFactors.card ≤ k ∧ l = j n}

theorem h_eq_sup_of_witness {k m : ℕ} (hm : IsJacobsthalBound k m) :
    h k = sSup (values k) := by
  have hmin : IsJacobsthalBound k (h k) :=
    Nat.sInf_mem (s := {l : ℕ | IsJacobsthalBound k l}) ⟨m, hm⟩
  have hb : ∀ y ∈ values k, y ≤ h k := by
    rintro _ ⟨n, hn, hk, rfl⟩
    exact Nat.sInf_le (s := {l : ℕ | hits n l}) (hmin n hn hk)
  have hne : (values k).Nonempty :=
    ⟨j 1, 1, one_pos, by simp, rfl⟩
  refine le_antisymm (Nat.sInf_le (s := {l : ℕ | IsJacobsthalBound k l}) ?_)
    (csSup_le hne hb)
  intro n hn hk u
  have hj : hits n (j n) :=
    Nat.sInf_mem (s := {l : ℕ | hits n l}) ⟨m, hm n hn hk⟩
  obtain ⟨i, hi, hcop⟩ := hj u
  have hle : j n ≤ sSup (values k) :=
    le_csSup ⟨h k, hb⟩ ⟨n, hn, hk, rfl⟩
  exact ⟨i, hi.trans_le hle, hcop⟩

theorem real_covering_of_survival (hs : Survival) (a : ℝ) :
    (fun x : ℝ => (Y ⌊x⌋₊ : ℝ)) =O[atTop] (scale a) := by
  obtain ⟨c, hc, hs⟩ := hs
  let b := max a 2
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hs b (le_max_right _ _),
    tendsto_w_atTop.eventually (eventually_gt_atTop 1),
    (tendsto_scale_atTop b).eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
      with x hx hw hlen hlog
  have hB : 0 < B x := div_pos (by linarith) (Real.log_pos hw)
  have hn : 0 < (lengthAt b x : ℝ) :=
    Nat.cast_pos.mpr (Nat.floor_pos.mpr hlen)
  have hs' : ∀ f : ℕ → ℕ, 0 < (survivors ⌊x⌋₊ (lengthAt b x) f).card := by
    intro f
    exact Nat.cast_pos (α := ℝ) |>.mp
      ((div_pos (mul_pos (mul_pos hc hn) (V₀_pos _)) (pow_pos hB 2)).trans_le (hx f))
  have hbd : BddAbove {y : ℕ | Covered ⌊x⌋₊ y} :=
    ⟨lengthAt b x, fun _ hy => (covered_lt_of_all_survive hs' hy).le⟩
  have hm : Covered ⌊x⌋₊ (Y ⌊x⌋₊) := Nat.sSup_mem ⟨0, covered_zero _⟩ hbd
  have hlt : (Y ⌊x⌋₊ : ℝ) < lengthAt b x :=
    Nat.cast_lt.mpr (covered_lt_of_all_survive hs' hm)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), one_mul, Real.norm_eq_abs]
  exact hlt.le.trans ((Nat.floor_le (zero_le_one.trans hlen)).trans
    ((scale_anti hlog (le_max_left _ _)).trans (le_abs_self _)))

/-- The two bounds in Theorem 1.1 with the exact conventions of the paper. -/
theorem paper_of_survival (hs : Survival) (a : ℝ) (ha : 0 < a) :
    ((fun x : ℝ => (Y ⌊x⌋₊ : ℝ)) =O[atTop] (scale a)) ∧
    ((fun k : ℕ => ((sSup (values k) : ℕ) : ℝ)) =O[atTop] (fun k : ℕ => scale a k)) := by
  refine ⟨real_covering_of_survival hs a, ?_⟩
  obtain ⟨C, hc, hC⟩ := jacobsthalDirect_of_survival hs a ha
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with k hk
  obtain ⟨m, hm, hml⟩ := hk
  have hle : h k ≤ m := Nat.sInf_le (s := {l : ℕ | IsJacobsthalBound k l}) hm
  rw [← h_eq_sup_of_witness hm, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs]
  exact (Nat.cast_le.mpr hle).trans
    (hml.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le))

end PrimeCover
