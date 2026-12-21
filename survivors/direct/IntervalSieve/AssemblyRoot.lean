module

public import IntervalSieve.Pruned
public import IntervalSieve.UpperChild

@[expose] public section

/-! # The gain from removing first-prime branches

Only two facts about the retained primes are used. Every available prime
through the target cutoff is retained, and no prime in the band is retained.
The rule need not be monotone between these thresholds. -/

noncomputable section
open Finset PrimeCover.SieveTree
namespace PrimeCover.IntervalSieve

private theorem root_available (f : ℕ → ℕ) (small x N p : ℕ) :
    p ∈ (root f small x N).available ↔ p.Prime ∧ small < p ∧ p ≤ x := by
  simp only [root, primesUpTo, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.1.2, h.2, h.1.1.2⟩,
    fun h => ⟨⟨⟨h.1.two_le, h.2.2⟩, h.1⟩, h.2.1⟩⟩

private theorem child_available (f : ℕ → ℕ) (small N : ℕ) {x p : ℕ} (hp : p ≤ x) :
    (child f (root f small x N) p).available =
      (primesUpTo p).filter (fun t => small < t ∧ t < p) := by
  ext t
  simp only [child, mem_filter, root_available, primesUpTo, mem_Icc]
  constructor
  · exact fun h => ⟨⟨⟨h.1.1.two_le, h.2.le⟩, h.1.1⟩, h.1.2.1, h.2⟩
  · exact fun h => ⟨⟨h.1.2, h.2.1, h.2.2.le.trans hp⟩, h.2.2⟩

private theorem same_child (f : ℕ → ℕ) (small N : ℕ) {x y p : ℕ}
    (hp : p ≤ y) (hy : y ≤ x) :
    child f (root f small y N) p = child f (root f small x N) p := by
  have ha := (child_available f small N hp).trans
    (child_available f small N (hp.trans hy)).symm
  exact congrArg (fun s => Node.mk (child f (root f small y N) p).points s [p]) ha

/-- Use the original children for the exact least-hit decomposition at a smaller cutoff. -/
private theorem small_count (f : ℕ → ℕ) (N : ℕ) {small y x : ℕ}
    (hs : small ≤ y) (hy : y ≤ x) :
    ((survivors y N f).card : ℝ) = raw (root f small x N) -
      ∑ p ∈ (root f small x N).available, if p ≤ y then
        count f (child f (root f small x N) p) else 0 := by
  have he : (root f small y N).available =
      (root f small x N).available.filter (fun p => p ≤ y) := by
    ext p
    simp only [mem_filter, root_available]
    exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.trans hy⟩, h.2.2⟩,
      fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩
  rw [← alive_root f hs, ← sum_filter, ← he]
  change count f (root f small y N) = _
  rw [leastHit_decomposition]
  refine congrArg (fun t => raw (root f small x N) - t) (sum_congr rfl ?_)
  intro p hp
  rw [same_child f small N ((root_available _ _ _ _ _).mp hp).2.2 hy]

private def credit (a z : ℝ) (p : ℕ) : ℝ :=
  (lengthAt a z : ℝ) * V₀ z *
    ((∏ t ∈ (primesUpTo p).filter (fun t => ⌊w z⌋₊ < t ∧ t < p),
      (1 - 1 / (t : ℝ))) / (p : ℝ))

private theorem credit_lower (a z : ℝ) (f : ℕ → ℕ) {p : ℕ} (hp : p ≤ ⌊z⌋₊) :
    0 ≤ credit a z p ∧ credit a z p ≤
      reference f (admission z) (sieveMass a z) (child f (start a z f) p) := by
  let u := child f (start a z f) p
  have he : u.available = (primesUpTo p).filter (fun t => ⌊w z⌋₊ < t ∧ t < p) :=
    child_available _ _ _ hp
  have hp' (t : ℕ) (ht : t ∈ u.available) : t.Prime := by
    rw [he] at ht
    exact (mem_filter.mp (mem_filter.mp ht).1).2
  have hbase : 0 ≤ ∏ t ∈ u.available, (1 - 1 / (t : ℝ)) := by
    apply prod_nonneg
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (hp' t ht).one_le
    exact sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one ht1).trans (by simp))
  have hu := upper_child f z u (by simp [u, child, start, root]) hp'
  have hid : credit a z p =
      sieveMass a z u * ∏ t ∈ u.available, (1 - 1 / (t : ℝ)) := by
    rw [credit, he, sieveMass, show u = child f (root f ⌊w z⌋₊ ⌊z⌋₊ (lengthAt a z)) p from rfl,
      mass_child, mass_root]
    ring
  rw [hid, sieveMass, reference_mass]
  exact ⟨mul_nonneg (mass_nonneg _ _ _) hbase, mul_le_mul_of_nonneg_left hu (mass_nonneg _ _ _)⟩

variable {k : ℕ} {z : ℝ} {keep : ℕ → Bool}

private theorem branch_comparison (a : ℝ) (f : ℕ → ℕ)
    (hs : Separates k z keep) (h0 : 0 ≤ fringe k z) {p : ℕ}
    (hp : p ∈ (start a z f).available) :
    let u := child f (start a z f) p
    let R := reference f (admission z) (sieveMass a z) u
    (if keep p then R - count f u else 0) ≤
      R - (if p ≤ ⌊fringe k z⌋₊ then count f u else 0) -
        (if p ∈ band k z then credit a z p else 0) := by
  obtain ⟨hpr, hlo, hhi⟩ := (root_available _ _ _ _ _).mp hp
  obtain ⟨hkeep, hdrop⟩ := hs p hpr hlo hhi
  have hc : 0 ≤ count f (child f (start a z f) p) := Nat.cast_nonneg _
  obtain ⟨hpos, hle⟩ := credit_lower a z f hhi
  dsimp only
  by_cases hk : keep p
  · have hb : p ∉ band k z := fun h => by
      have hfalse := hdrop (mem_filter.mp h).2
      simp [hk] at hfalse
    rw [ite_eq_left hk, ite_eq_right hb, sub_zero]
    exact sub_le_sub_left (by split <;> first | exact le_rfl | exact hc) _
  · have hy : ¬ p ≤ ⌊fringe k z⌋₊ := fun h =>
      hk (hkeep ((Nat.cast_le.mpr h).trans (Nat.floor_le h0)))
    rw [ite_eq_right hk, ite_eq_right hy, sub_zero, sub_nonneg]
    split
    · exact hle
    · exact hpos.trans hle

/-- Pay for each removed prime in the band from its own odd reference.
Counting at the smaller cutoff can only add survivors. -/
theorem root_comparison (a : ℝ) (f : ℕ → ℕ) (hs : Separates k z keep)
    (hw : 0 ≤ w z) (hlo : w z ≤ fringe k z) (hhi : fringe k z ≤ z) :
    let v := start a z f
    let R := reference f (admission z) (sieveMass a z)
    raw v - sieveMass a z v + (∑ p ∈ v.available,
      if keep p then R (child f v p) - count f (child f v p) else 0) ≤
      ((survivors ⌊fringe k z⌋₊ (lengthAt a z) f).card : ℝ) -
        R v - (lengthAt a z : ℝ) * trimWeight k z := by
  let v := start a z f
  have sub : band k z ⊆ v.available := by
    intro p hp
    obtain ⟨hpr, hgt⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hpr, ?_⟩
    exact Nat.cast_lt.mp ((Nat.floor_le hw).trans_lt (by linarith : w z < (p : ℝ)))
  have hc := sum_le_sum (s := v.available)
    (fun p hp => branch_comparison a f hs (hw.trans hlo) hp)
  have hcredit : (∑ p ∈ v.available, if p ∈ band k z then credit a z p else 0) =
      (lengthAt a z : ℝ) * trimWeight k z := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, trimWeight, ← mul_assoc, mul_sum]
    rfl
  simp only [sum_sub_distrib, hcredit] at hc
  have hcount := small_count f (lengthAt a z) (Nat.floor_mono hlo) (Nat.floor_mono hhi)
  have hstep := reference_step f (admission z) (sieveMass a z) v
  rw [show children (admission z) v = v.available by simp [children, v, start, root]] at hstep
  dsimp only
  rw [hcount, hstep]
  simp only [v, start] at hc ⊢
  linarith only [hc]

end PrimeCover.IntervalSieve
