module

public import PrimeCover.Tree

@[expose] public section

/-! # Cut sums under restriction of the first prime

The tree accounting follows Hoonseok Yoon's PrimeCover.Tree (Apache-2.0).
The three nonnegative charges are paid on every branch. On a deleted
branch the signed gain vanishes, so its net contribution is nonpositive. -/

noncomputable section
open Finset PrimeCover.SieveTree
namespace PrimeCover.IntervalSieve

variable (f : ℕ → ℕ) (inc : Node → ℕ → Bool) (stop : Node → Bool)

theorem cut_nonneg {inside boundary : Node → ℝ}
    (hi : ∀ u, 0 ≤ inside u) (hb : ∀ u, 0 ≤ boundary u) (n : ℕ) (u : Node) :
    0 ≤ cutSum f inc stop inside boundary n u := by
  induction n generalizing u with
  | zero => exact hb u
  | succ n ih =>
    rw [cutSum]
    split
    · exact hb u
    · exact add_nonneg (hi _) (sum_nonneg fun _ _ => ih _)

variable (μ : Node → ℝ) (early good : Node → Bool) (cap : Node → ℕ) (keep : ℕ → Bool)

private theorem first_prime (g : Node → ℝ) (p : ℕ) (n : ℕ) (u : Node)
    (hs : ∃ l, u.path.reverse = p :: l) :
    cutSum f inc stop 0 (fun t => if keep (t.path.reverse.headD 0) then g t else 0) n u =
      if keep p then cutSum f inc stop 0 g n u else 0 := by
  induction n generalizing u with
  | zero =>
    obtain ⟨l, hl⟩ := hs
    simp [cutSum, hl]
  | succ n ih =>
    obtain ⟨l, hl⟩ := hs
    have hq (q : ℕ) : ∃ r, (child f u q).path.reverse = p :: r :=
      ⟨l ++ [q], by simp [child, hl]⟩
    simp only [cutSum, fun q => ih _ (hq q)]
    cases hk : keep p <;> simp [hl, hk]

private theorem branch_charge (he : ∀ u, early u → Even u.path.length)
    (hg : ∀ u, good u → EndsBy f inc (cap u) u) (n : ℕ) (v : Node)
    (hv : v.path = []) (p : ℕ) :
    let u := child f v p
    cutSum f inc stop 0 (fun t => if keep (t.path.reverse.headD 0) then
        earlyGain f inc μ early t else 0) n u -
      cutSum f inc stop (fun t => |raw t - μ t|) 0 n u -
      cutSum f inc stop 0 (goodCost f inc μ early good cap) n u -
      cutSum f inc stop 0 (badCost f inc μ early good) n u ≤
      if keep p then reference f inc μ u - count f u else 0 := by
  let u := child f v p
  have hs : ∃ l, u.path.reverse = p :: l := ⟨[], by simp [u, child, hv]⟩
  dsimp only
  rw [first_prime f inc stop keep _ p n u hs]
  by_cases hk : keep p
  · rw [ite_eq_left hk, ite_eq_left hk]
    have h := assembled_cut f inc stop μ early good cap he hg n u
    have hsign : sign u = -1 := by simp [u, sign, child, hv]
    rw [hsign, neg_one_mul, neg_sub] at h
    exact h
  · rw [ite_eq_right hk, ite_eq_right hk]
    have hi := cut_nonneg f inc stop (inside := fun t => |raw t - μ t|) (boundary := 0)
      (fun _ => abs_nonneg _) (fun _ => le_rfl) n u
    have hc := cut_nonneg f inc stop (inside := 0)
      (boundary := goodCost f inc μ early good cap) (fun _ => le_rfl)
      (fun t => by
        unfold goodCost
        split
        · exact le_rfl
        split
        · exact sum_nonneg fun _ _ => abs_nonneg _
        · exact le_rfl) n u
    have hb := cut_nonneg f inc stop (inside := 0)
      (boundary := badCost f inc μ early good) (fun _ => le_rfl)
      (fun t => by
        unfold badCost
        split
        · exact le_rfl
        split
        · exact le_rfl
        · exact add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) n u
    exact sub_nonpos.mpr ((sub_nonpos.mpr ((sub_nonpos.mpr hi).trans hc)).trans hb)

/-- Below the root, every descendant of a given child has the same first prime. -/
theorem root_cut (he : ∀ u, early u → Even u.path.length)
    (hg : ∀ u, good u → EndsBy f inc (cap u) u) (n : ℕ) (v : Node) (hv : v.path = [])
    (hstop : stop v = false) (hn : 0 < n) :
    cutSum f inc stop 0 (fun t => if keep (t.path.reverse.headD 0) then
        earlyGain f inc μ early t else 0) n v -
      cutSum f inc stop (fun t => |raw t - μ t|) 0 n v -
      cutSum f inc stop 0 (goodCost f inc μ early good cap) n v -
      cutSum f inc stop 0 (badCost f inc μ early good) n v ≤
    raw v - μ v + ∑ p ∈ v.available,
      if keep p then reference f inc μ (child f v p) - count f (child f v p) else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have H := sum_le_sum (s := v.available)
    (fun p _ => branch_charge f inc stop μ early good cap keep he hg n v hv p)
  have hroot : children inc v = v.available := by simp [children, hv]
  simp only [sum_sub_distrib] at H
  simp only [cutSum, hstop, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, zero_add, hroot]
  linarith only [H, neg_abs_le (raw v - μ v)]

end PrimeCover.IntervalSieve
