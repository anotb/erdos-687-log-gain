module

public import IntervalSieve.AssemblyCut
public import IntervalSieve.AssemblyRoot
public import PrimeCover.Reduction

@[expose] public section

/-! # A lower bound after changing the first-prime cutoff

The reference comparison uses Hoonseok Yoon's PrimeCover.Reduction
(Apache-2.0). The three original cost bounds still suffice after pruning.
The complete extra contribution of the band therefore survives. -/

noncomputable section
open Filter PrimeCover.SieveTree
namespace PrimeCover.IntervalSieve

private theorem fringe_range (k : ℕ) :
    ∀ᶠ z : ℝ in atTop, 0 ≤ w z ∧ w z ≤ fringe k z ∧ fringe k z ≤ z := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((k+1 : ℕ) : ℝ) (s := 1)
    zero_lt_one).bound zero_lt_one
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop 1)] with z hs hz hl hll
  have hz0 := zero_lt_one.trans hz
  have hl0 := Real.log_pos hz
  change ‖Real.log z ^ ((k+1 : ℕ) : ℝ)‖ ≤ 1 * ‖z ^ (1 : ℝ)‖ at hs
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (pow_pos hl0 _), abs_of_pos hz0, one_mul, pow_succ'] at hs
  have hw : w z ≤ Real.log z :=
    div_le_self hl0.le (one_le_pow₀ (show 1 ≤ Real.log (Real.log z) from hll))
  exact ⟨div_nonneg hl0.le (sq_nonneg _), hw.trans ((le_div_iff₀ (pow_pos hl0 k)).mpr hs),
    div_le_self hz0.le (one_le_pow₀ hl)⟩

/-- Compare the retained cut with the full reference at the original length.
The early gain needs only an aggregate sign, while each loss is bounded
on the entire cut. -/
theorem assemble {c : ℝ} (h : ∀ k : ℕ, 1 ≤ k → PrunedEstimates k c)
    (hr : ReferenceMargin c) : PrunedBound := by
  intro k hk a ha
  obtain ⟨K, hK⟩ := h k hk a ha
  unfold ReferenceMargin at hr
  filter_upwards [hr, hK, eventually_included_depth K, fringe_range k]
    with z hm hz hdepth hfr
  intro f
  obtain ⟨stop, early, good, n, keep, he, hg, hs, hstop, hn, hu, hi, hgood, hbad⟩ := hz f
  have hroot : 4 * (c * (lengthAt a z : ℝ) * V₀ z / B z ^ 2) ≤
      reference f (admission z) (sieveMass a z) (start a z f) := by
    rw [start, root_reference_eq]
    apply le_trans _ (mul_le_mul_of_nonneg_left hm
      (mul_nonneg (Nat.cast_nonneg _) (V₀_pos z).le))
    exact le_of_eq (by ring)
  have hnet := (root_cut f (admission z) stop (sieveMass a z) early good
    (fun _ => K + 1) keep he (fun u hgood => hdepth f _ u (hg u hgood).1 (hg u hgood).2)
    n (start a z f) rfl hstop hn).trans (root_comparison a f hs hfr.1 hfr.2.1 hfr.2.2)
  have hi0 := cut_nonneg f (admission z) stop
    (inside := fun u => |raw u - sieveMass a z u|) (boundary := 0)
    (fun _ => abs_nonneg _) (fun _ => le_rfl) n (start a z f)
  unfold gain retained at hu
  linarith only [hnet, hi0, hi, hu, hgood, hbad, hroot]

end PrimeCover.IntervalSieve
