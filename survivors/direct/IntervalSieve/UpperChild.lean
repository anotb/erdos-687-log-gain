module

public import PrimeCover.Reference

@[expose] public section

/-! # The odd-depth polynomial majorizes the full Euler product

The ordered product identity gives the recurrence with every child present.
At even depth the sieve keeps every term. At odd depth deleting terms from
that recurrence can only increase its value.
-/

noncomputable section
open PrimeCover.SieveTree
namespace PrimeCover.IntervalSieve

private def density (v : Node) : ℝ :=
  ∏ p ∈ v.available, (1 - 1 / (p : ℝ))

private theorem density_step (f : ℕ → ℕ) (v : Node) :
    density v = 1 - ∑ p ∈ v.available, density (child f v p) / (p : ℝ) := by
  simpa only [density, child, div_eq_mul_inv, one_mul, mul_one, mul_comm] using
    Finset.prod_one_sub_ordered v.available (fun p => 1 / (p : ℝ))

private theorem density_nonneg (v : Node) (hp : ∀ p ∈ v.available, p.Prime) :
    0 ≤ density v := by
  apply Finset.prod_nonneg
  intro p h
  have hone : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (hp p h).pos
  exact sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one hone).trans (by simp))

private theorem signed_compare (f : ℕ → ℕ) (admit : Node → ℕ → Bool)
    (v : Node) (hp : ∀ p ∈ v.available, p.Prime) :
    sign v * polynomial f admit v ≤ sign v * density v := by
  have hprime (p : ℕ) : ∀ q ∈ (child f v p).available, q.Prime :=
    fun q hq => hp q (Finset.mem_filter.mp hq).1
  have hs :
      ∑ p ∈ children admit v, sign (child f v p) * polynomial f admit (child f v p) / p ≤
      ∑ p ∈ children admit v, sign (child f v p) * density (child f v p) / p := by
    apply Finset.sum_le_sum
    intro p h
    exact div_le_div_of_nonneg_right (signed_compare f admit (child f v p) (hprime p))
      (Nat.cast_nonneg p)
  simp only [sign_child, neg_mul, neg_div, mul_div_assoc, Finset.sum_neg_distrib,
    ← Finset.mul_sum] at hs
  rw [polynomial_step, density_step f v]
  rcases Nat.even_or_odd v.path.length with he | ho
  · have hall : children admit v = v.available := ite_eq_left he
    rw [hall] at hs ⊢
    rw [mul_sub, mul_sub]
    exact sub_le_sub le_rfl (neg_le_neg_iff.mp hs)
  · have hle : ∑ p ∈ children admit v, density (child f v p) / p ≤
        ∑ p ∈ v.available, density (child f v p) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg (children_subset admit v)
        (fun p _ _ => div_nonneg (density_nonneg _ (hprime p)) (Nat.cast_nonneg p))
    have hsign : sign v = -1 := ho.neg_one_pow
    simp only [hsign, neg_one_mul, neg_neg, neg_sub] at hs ⊢
    exact sub_le_sub (hs.trans hle) le_rfl
termination_by v.available.card
decreasing_by exact available_lt f admit h

/-- An odd node gives an upper bound for its untruncated Euler product. -/
theorem upper_child (f : ℕ → ℕ) (z : ℝ) (v : Node) (hodd : Odd v.path.length)
    (hp : ∀ p ∈ v.available, p.Prime) :
    ∏ p ∈ v.available, (1 - 1 / (p : ℝ)) ≤ polynomial f (admission z) v := by
  have hsign : sign v = -1 := hodd.neg_one_pow
  simpa only [hsign, neg_one_mul, neg_le_neg_iff, density] using
    signed_compare f (admission z) v hp

end PrimeCover.IntervalSieve
