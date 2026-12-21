/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Boundary

@[expose] public section

/-! # Turning the mean on the entire tag bin into a gain at the actual stops

The auxiliary counts need agree with the actual counts only on the aligned
subfamily. The lower bound is applied before deleting unaligned primes.
The error from that deletion uses a cardinality estimate, so the bin width
enters exactly once.
-/
noncomputable section
open Finset
open scoped Classical
namespace PrimeCover.SieveTree.Stops

variable {K : ℕ} {a z : ℝ} {f : ℕ → ℕ} {e : Node → Bool}

/-- The part of the tag bin that yields stops is G. The other members of P
are retained in the average even if they do not give admitted vertices. -/
structure Group (a z : ℝ) (f : ℕ → ℕ) (E : Finset Node) where
  P : Finset ℕ
  G : Finset ℕ
  node : ℕ → Node
  aux : ℕ → ℝ
  weight : ℕ → ℝ
  lo : ℝ
  C : ℝ
  η : ℝ
  subset : G ⊆ P
  bij : E = G.image node
  injective : Set.InjOn node G
  lo_nonneg : 0 ≤ lo
  C_nonneg : 0 ≤ C
  width : ∀ p ∈ P, lo ≤ weight p ∧ weight p ≤ 2 * lo
  near : (1 - η) * P.card ≤ (G.card : ℝ)
  tolerance : 2 * C * η ≤ 5/100
  count_eq : ∀ p ∈ G, count f (node p) = aux p
  upper : ∀ p ∈ P, aux p ≤ C * weight p
  average : (39/100 : ℝ) * ∑ p ∈ P, weight p ≤ ∑ p ∈ P, aux p
  cap : ∀ p ∈ G, reference f (admission z) (sieveMass a z) (node p) ≤ 33/100 * weight p

namespace Group
variable {E : Finset Node} (b : Group a z f E)

theorem lost :
    ∑ p ∈ b.P \ b.G, b.aux p ≤ 5/100 * ∑ p ∈ b.P, b.weight p := by
  have hcard : ((b.P \ b.G).card : ℝ) ≤ b.η * b.P.card := by
    rw [card_sdiff_of_subset b.subset, Nat.cast_sub (card_le_card b.subset)]
    linarith [b.near]
  have hmass : (b.P.card : ℝ) * b.lo ≤ ∑ p ∈ b.P, b.weight p := by
    simpa only [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := b.P) (fun p hp => (b.width p hp).1)
  have h0 := b.lo_nonneg
  have h1 := b.C_nonneg
  calc
    _ ≤ ∑ _ ∈ b.P \ b.G, b.C * (2 * b.lo) :=
      sum_le_sum fun p hp => (b.upper p (mem_sdiff.mp hp).1).trans
        (mul_le_mul_of_nonneg_left (b.width p (mem_sdiff.mp hp).1).2 h1)
    _ ≤ b.η * b.P.card * (b.C * (2 * b.lo)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * b.C * b.η * ((b.P.card : ℝ) * b.lo) := by ring
    _ ≤ _ := mul_le_mul b.tolerance hmass (by positivity) (by norm_num)

include b in
theorem correction :
    0 ≤ ∑ u ∈ E, (count f u - reference f (admission z) (sieveMass a z) u) := by
  have hmass : (∑ p ∈ b.G, b.weight p) ≤ ∑ p ∈ b.P, b.weight p :=
    sum_le_sum_of_subset_of_nonneg b.subset (fun p hp _ => b.lo_nonneg.trans (b.width p hp).1)
  have h0 := sum_nonneg (s := b.P) fun p hp => b.lo_nonneg.trans (b.width p hp).1
  have hcap := sum_le_sum (s := b.G) b.cap
  rw [← mul_sum] at hcap
  have htotal := sum_sdiff (f := b.aux) b.subset
  have he : ∑ p ∈ b.G, count f (b.node p) = ∑ p ∈ b.G, b.aux p := sum_congr rfl b.count_eq
  rw [b.bij, sum_image b.injective, sum_sub_distrib, he]
  linarith only [hmass, h0, hcap, htotal, b.average, b.lost]

end Group

def earlyStops (K : ℕ) (a z : ℝ) (f : ℕ → ℕ) (e : Node → Bool) :=
  (terminal K a z f e).filter fun u => e u = true

/-- The key can record the ordered labels, the tag position and the tuple
outside that position. No injectivity of a globally defined tag map is used. -/
theorem profitable_of_groups {ι : Type} [DecidableEq ι] (key : Node → ι)
    (he : ∀ u, e u → Even u.path.length)
    (hb : ∀ j ∈ (earlyStops K a z f e).image key,
      Nonempty (Group a z f ((earlyStops K a z f e).filter fun u => key u = j))) :
    Profitable K a z f e := by
  refine ⟨he, ?_⟩
  let F := earlyStops K a z f e
  let gain := fun v => count f v - reference f (admission z) (sieveMass a z) v
  change 0 ≤ ∑ u ∈ terminal K a z f e, if e u then gain u else 0
  rw [← sum_filter]
  change 0 ≤ ∑ u ∈ F, gain u
  rw [← sum_fiberwise_of_maps_to (g := key) (t := F.image key)
    (fun _ hu => mem_image_of_mem key hu) gain]
  exact sum_nonneg fun j hj => (hb j hj).elim fun b => b.correction

end PrimeCover.SieveTree.Stops
