import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.SeparatedInversePowerSums

/- Adapted from the analytic number theory library of lixiang90 at project revision 0851ae8f, AnalyticNumberTheory.AnalyticTools.HilbertKernelEstimates, Apache License 2.0. -/
open Finset Real

namespace AnalyticNumberTheory.AnalyticTools

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem univ_gap_max (x δ : ι→ℝ) (hsep : ∀i j, i≠j → δ i≤|x i-x j|)
    {s i : ι} (hi : i∈univ.erase s) : max (δ s) (δ i)≤|x i-x s| := by
  have h := (mem_erase.mp hi).1
  exact max_le ((hsep s i h.symm).trans_eq (abs_sub_comm ..)) (hsep i s h)

 

theorem hilbert_quadratic_row (x δ : ι→ℝ) (hδ : ∀i, 0<δ i)
    (hsep : ∀i j, i≠j → δ i≤|x i-x j|) (s : ι) :
    (∑r,δ r/(x r-x s)^2)≤π^2/(3*δ s) := by
  rw [←sum_erase_add univ _ (mem_univ s)]
  simpa only [sub_self,zero_pow (by decide : 2≠0),div_zero,add_zero] using
    sum_separated_inverse_square (univ.erase s) x δ (hδ s) (fun i _ => hδ i)
      (fun _ hi => univ_gap_max x δ hsep hi) (fun i _ j _ => hsep i j)

 

theorem hilbert_quartic_row (x δ : ι→ℝ) (hδ : ∀i, 0<δ i)
    (hsep : ∀i j, i≠j → δ i≤|x i-x j|) (s : ι) :
    (∑r,δ r/(x r-x s)^4)≤π^4/(45*δ s^3) := by
  rw [←sum_erase_add univ _ (mem_univ s)]
  simpa only [sub_self,zero_pow (by decide : 4≠0),div_zero,add_zero] using
    sum_separated_inverse_fourth (univ.erase s) x δ (hδ s) (fun i _ => hδ i)
      (fun _ hi => univ_gap_max x δ hsep hi) (fun i _ j _ => hsep i j)

end AnalyticNumberTheory.AnalyticTools
