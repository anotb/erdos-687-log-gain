module

public import PrimeCover.Covering
public import PrimeCover.Deletion
public import PrimeCover.Euler
public import PrimeCover.Size

@[expose] public section

/-! # Reduction of the five claims to one survivor theorem

The main analytic lower bound is an explicit antecedent throughout. -/
noncomputable section
open Filter
namespace PrimeCover

theorem jacobsthalDirect_of_survival : Survival → JacobsthalDirect := by
  rintro ⟨c, hc, hs⟩ b hb
  refine ⟨1, zero_lt_one, ?_⟩
  obtain ⟨z₀, hz₀⟩ := eventually_atTop.1
    ((hs (b + 8) (by linarith)).and (factor_lower tendsto_w_atTop))
  filter_upwards [deletion_budget b c hb hc,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z₀)] with k hk h₀
  obtain ⟨z, hkz, hz, hlen, hcost⟩ := hk
  obtain ⟨hsz, hf⟩ := hz₀ z (h₀.trans hkz)
  refine ⟨lengthAt (b + 8) z, jacobsthal_of_count _ _ _ hz ?_, by simpa using hlen⟩
  intro f
  exact hcost.trans_le ((hf _ (mul_nonneg hc.le (Nat.cast_nonneg _))).trans (hsz f))

/-- The two asymptotic conclusions, conditional only on the quantitative survivor estimate. -/
theorem both_of_survival (hs : Survival) : Covering ∧ Jacobsthal :=
  ⟨covering_of_direct (coveringDirect_of_survival hs),
   jacobsthal_of_direct (jacobsthalDirect_of_survival hs)⟩

theorem main_of_survival (hs : Survival) : Main :=
  ⟨hs, coveringDirect_of_survival hs, jacobsthalDirect_of_survival hs,
    both_of_survival hs⟩

theorem main_iff_survival : Main ↔ Survival :=
  ⟨fun h => h.1, main_of_survival⟩

end PrimeCover
