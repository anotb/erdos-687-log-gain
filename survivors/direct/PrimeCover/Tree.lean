/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Statement
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Finite decreasing-prime trees

A node records the actual points hit so far, the available primes and the path in
reverse order. A general admission rule may omit children at odd depth. A cut is
specified by a stopping predicate and a finite depth limit.

No estimate for an individual progression enters the sign arguments.
-/

noncomputable section
namespace PrimeCover.SieveTree

structure Node where
  points : Finset ℕ
  available : Finset ℕ
  path : List ℕ

/-- The first sieve removes all prescribed classes up to the small cutoff. -/
def root (a : ℕ → ℕ) (small x N : ℕ) : Node where
  points := survivors small N a
  available := (primesUpTo x).filter fun p => small < p
  path := []

/-- At a child we require the hit at p and retain only smaller available primes. -/
def child (a : ℕ → ℕ) (v : Node) (p : ℕ) : Node where
  points := v.points.filter fun n => n ≡ a p [MOD p]
  available := v.available.filter fun t => t < p
  path := p :: v.path

def alive (a : ℕ → ℕ) (v : Node) : Finset ℕ :=
  v.points.filter fun n => ∀ p ∈ v.available, ¬ n ≡ a p [MOD p]

theorem alive_root (a : ℕ → ℕ) {small x N : ℕ} (h : small ≤ x) :
    alive a (root a small x N) = survivors x N a := by
  apply Finset.ext
  intro n
  constructor
  · intro hn
    obtain ⟨hsmall, hlarge⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn', hs⟩ := Finset.mem_filter.mp (show n ∈ survivors small N a from hsmall)
    refine Finset.mem_filter.mpr ⟨hn', ?_⟩
    intro p hp
    rcases le_or_gt p small with hps | hsp
    · have pp : p.Prime := (Finset.mem_filter.mp hp).2
      exact hs p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pp.two_le, hps⟩, pp⟩)
    · exact hlarge p (Finset.mem_filter.mpr ⟨hp, hsp⟩)
  · intro hn
    obtain ⟨hn', hav⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hn', ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨hi, pp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp₂, hps⟩ := Finset.mem_Icc.mp hi
      exact hav p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp₂, hps.trans h⟩, pp⟩)
    · intro p hp
      exact hav p (Finset.mem_filter.mp hp).1

theorem mem_alive_child {a : ℕ → ℕ} {v : Node} {p n : ℕ} :
    n ∈ alive a (child a v p) ↔ n ∈ v.points ∧ n ≡ a p [MOD p] ∧
      ∀ t ∈ v.available, t < p → ¬ n ≡ a t [MOD t] := by
  simp [alive, child, and_assoc]

theorem children_disjoint (a : ℕ → ℕ) (v : Node) :
    (v.available : Set ℕ).PairwiseDisjoint (fun p => alive a (child a v p)) := by
  intro p hp q hq hpq
  refine Finset.disjoint_left.mpr ?_
  intro n hn hn'
  obtain ⟨_, hnp, hltp⟩ := mem_alive_child.mp hn
  obtain ⟨_, hnq, hltq⟩ := mem_alive_child.mp hn'
  rcases lt_or_gt_of_ne hpq with h | h
  · exact hltq p hp h hnp
  · exact hltp q hq h hnq

/-- Each removed point belongs to the child indexed by its least available hit. -/
theorem leastHit_partition (a : ℕ → ℕ) (v : Node) :
    v.points \ alive a v = v.available.biUnion (fun p => alive a (child a v p)) := by
  ext n
  rw [Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hn, hdead⟩
    let hits := v.available.filter fun p => n ≡ a p [MOD p]
    have hex : hits.Nonempty := by
      by_contra h
      apply hdead
      refine Finset.mem_filter.mpr ⟨hn, ?_⟩
      intro p hp hnp
      exact h ⟨p, Finset.mem_filter.mpr ⟨hp, hnp⟩⟩
    obtain ⟨hp, hnp⟩ := Finset.mem_filter.mp (hits.min'_mem hex)
    refine ⟨hits.min' hex, hp, mem_alive_child.mpr ⟨hn, hnp, ?_⟩⟩
    intro t ht hlt hnt
    exact (not_le_of_gt hlt) (hits.min'_le t (Finset.mem_filter.mpr ⟨ht, hnt⟩))
  · rintro ⟨p, hp, h⟩
    obtain ⟨hn, hnp, _⟩ := mem_alive_child.mp h
    exact ⟨hn, fun ha => (Finset.mem_filter.mp ha).2 p hp hnp⟩

def raw (v : Node) : ℝ := v.points.card

def count (a : ℕ → ℕ) (v : Node) : ℝ := (alive a v).card

/-- The exact sieve recurrence, before omissions or stops. -/
theorem leastHit_decomposition (a : ℕ → ℕ) (v : Node) :
    count a v = raw v - ∑ p ∈ v.available, count a (child a v p) := by
  have h := Finset.card_sdiff_add_card_eq_card
    (show alive a v ⊆ v.points from Finset.filter_subset _ _)
  rw [leastHit_partition, Finset.card_biUnion (children_disjoint a v), add_comm] at h
  apply eq_sub_iff_add_eq.mpr
  simpa only [count, raw, Nat.cast_add, Nat.cast_sum] using
    congrArg (fun n : ℕ => (n : ℝ)) h

/-- Admission can depend on the whole path. At even depth we keep every child. -/
def children (admit : Node → ℕ → Bool) (v : Node) : Finset ℕ :=
  if Even v.path.length then v.available else v.available.filter fun p => admit v p

def sign (v : Node) : ℝ := (-1 : ℝ) ^ v.path.length

@[simp] theorem sign_child (a : ℕ → ℕ) (v : Node) (p : ℕ) :
    sign (child a v p) = -sign v := by
  simp [sign, child, pow_succ]

@[simp] theorem abs_sign (v : Node) : |sign v| = 1 := abs_neg_one_pow _

theorem signed_step (a : ℕ → ℕ) (admit : Node → ℕ → Bool) (v : Node) :
    sign v * raw v +
      ∑ p ∈ children admit v, sign (child a v p) * count a (child a v p) ≤
    sign v * count a v := by
  rw [leastHit_decomposition a v]
  simp only [sign_child, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rcases Nat.even_or_odd v.path.length with h | h
  · simp [children, h, sub_eq_add_neg, mul_add]
  · have hs : sign v = -1 := h.neg_one_pow
    have hs' : children admit v ⊆ v.available := by
      rw [children, ite_eq_right (Nat.not_even_iff_odd.mpr h)]
      exact Finset.filter_subset _ _
    have hle : ∑ p ∈ children admit v, count a (child a v p) ≤
        ∑ p ∈ v.available, count a (child a v p) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => Nat.cast_nonneg _)
    rw [hs]
    simp only [neg_one_mul, neg_neg, neg_sub]
    linarith

variable (a : ℕ → ℕ) (admit : Node → ℕ → Bool)

theorem children_subset (v : Node) : children admit v ⊆ v.available := by
  unfold children
  split
  · exact Finset.Subset.refl _
  · exact Finset.filter_subset _ _

theorem available_lt {v : Node} {p : ℕ} (hp : p ∈ children admit v) :
    (child a v p).available.card < v.available.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨p, children_subset admit v hp, lt_irrefl _⟩)

/-- A bound on the depth of included descendants, allowing a bound much
smaller than the number of available primes. -/
def EndsBy : ℕ → Node → Prop
  | 0, v => children admit v = ∅
  | n + 1, v => ∀ p ∈ children admit v, EndsBy n (child a v p)

theorem endsBy_of_card {v : Node} {n : ℕ} (hn : v.available.card ≤ n) :
    EndsBy a admit n v := by
  induction n generalizing v with
  | zero =>
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    exact (Nat.not_lt_zero _) ((available_lt a admit hp).trans_le hn)
  | succ n ih =>
    intro p hp
    exact ih (Nat.lt_succ_iff.mp ((available_lt a admit hp).trans_le hn))

/-- Sum of a weight over all included descendants at a fixed relative depth. -/
def depthTotal (wt : Node → ℝ) : ℕ → Node → ℝ
  | 0, v => wt v
  | m + 1, v => ∑ p ∈ children admit v, depthTotal wt m (child a v p)

def alternating (wt : Node → ℝ) (n : ℕ) (v : Node) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * depthTotal a admit wt m v

@[simp] theorem alternating_zero (wt : Node → ℝ) (v : Node) :
    alternating a admit wt 0 v = wt v := by
  simp [alternating, depthTotal]

theorem alternating_succ (wt : Node → ℝ) (n : ℕ) (v : Node) :
    alternating a admit wt (n + 1) v =
      wt v - ∑ p ∈ children admit v, alternating a admit wt n (child a v p) := by
  unfold alternating
  rw [Finset.sum_range_succ', add_comm, sub_eq_add_neg]
  simp only [depthTotal, pow_zero, one_mul, pow_succ, mul_neg_one, neg_mul,
    Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Once every branch has ended, further zero levels change nothing. -/
theorem alternating_eq_of_endsBy (wt : Node → ℝ) {v : Node} {m n : ℕ}
    (hm : EndsBy a admit m v) (hn : EndsBy a admit n v) :
    alternating a admit wt m v = alternating a admit wt n v := by
  induction m generalizing v n with
  | zero =>
    change children admit v = ∅ at hm
    cases n with
    | zero => rfl
    | succ n => simp [alternating_succ, hm]
  | succ m ih =>
    cases n with
    | zero =>
      change children admit v = ∅ at hn
      simp [alternating_succ, hn]
    | succ n =>
      rw [alternating_succ, alternating_succ]
      refine congrArg (fun t => wt v - t) (Finset.sum_congr rfl ?_)
      intro p hp
      exact ih (hm p hp) (hn p hp)

/-- The unnormalised reference value uses the full included subtree. -/
def reference (μ : Node → ℝ) (v : Node) : ℝ :=
  alternating a admit μ v.available.card v

theorem reference_step (μ : Node → ℝ) (v : Node) :
    reference a admit μ v =
      μ v - ∑ p ∈ children admit v, reference a admit μ (child a v p) := by
  have ht : EndsBy a admit (v.available.card + 1) v := endsBy_of_card a admit (Nat.le_succ _)
  unfold reference
  rw [alternating_eq_of_endsBy a admit μ (endsBy_of_card a admit le_rfl) ht, alternating_succ]
  refine congrArg (fun t => μ v - t) (Finset.sum_congr rfl ?_)
  intro p hp
  exact alternating_eq_of_endsBy a admit μ (ht p hp) (endsBy_of_card a admit le_rfl)

theorem signed_expansion_le {v : Node} {n : ℕ} (hn : EndsBy a admit n v) :
    sign v * alternating a admit raw n v ≤ sign v * count a v := by
  induction n generalizing v with
  | zero =>
    change children admit v = ∅ at hn
    simpa only [hn, alternating_zero, Finset.sum_empty, add_zero] using signed_step a admit v
  | succ n ih =>
    rw [alternating_succ, mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine le_trans (add_le_add le_rfl (Finset.sum_le_sum ?_)) (signed_step a admit v)
    intro p hp
    simpa only [sign_child, neg_mul] using ih (hn p hp)

def depthLoss (μ : Node → ℝ) (n : ℕ) (v : Node) : ℝ :=
  ∑ m ∈ Finset.range (n + 1),
    |depthTotal a admit raw m v - depthTotal a admit μ m v|

/-- Absolute values are taken after summing each depth, even when
the individual descendant counts are zero or one. -/
theorem signed_depth_error (μ : Node → ℝ) {v : Node} {n : ℕ} (hn : EndsBy a admit n v) :
    -depthLoss a admit μ n v ≤ sign v * (count a v - reference a admit μ v) := by
  have hr : reference a admit μ v = alternating a admit μ n v :=
    alternating_eq_of_endsBy a admit μ (endsBy_of_card a admit le_rfl) hn
  rw [hr, mul_sub]
  refine le_trans ?_ (sub_le_sub (signed_expansion_le a admit hn) le_rfl)
  unfold depthLoss alternating
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro m _
  rw [← mul_sub, ← mul_sub]
  simpa only [abs_mul, abs_sign, abs_neg_one_pow, one_mul] using
    neg_abs_le (sign v * ((-1 : ℝ) ^ m *
      (depthTotal a admit raw m v - depthTotal a admit μ m v)))

/-- A cut sums one charge for each expanded node and another for each terminal node.
Depth zero is always terminal. Stopping at any vertex precludes all lower charges. -/
def cutSum (stop : Node → Bool) (inside boundary : Node → ℝ) : ℕ → Node → ℝ
  | 0, v => boundary v
  | n + 1, v => if stop v then boundary v else
      inside v + ∑ p ∈ children admit v, cutSum stop inside boundary n (child a v p)

variable (stop : Node → Bool)

theorem cutSum_mono {f g F G : Node → ℝ}
    (hi : ∀ u, f u ≤ F u) (hb : ∀ u, g u ≤ G u) (n : ℕ) (v : Node) :
    cutSum a admit stop f g n v ≤ cutSum a admit stop F G n v := by
  induction n generalizing v with
  | zero => exact hb v
  | succ n ih =>
    simp only [cutSum]
    split
    · exact hb v
    · exact add_le_add (hi v) (Finset.sum_le_sum (fun p _ => ih (child a v p)))

theorem cutSum_sub (f g F G : Node → ℝ) (n : ℕ) (v : Node) :
    cutSum a admit stop (fun u => f u - F u) (fun u => g u - G u) n v =
      cutSum a admit stop f g n v - cutSum a admit stop F G n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [cutSum, ih, Finset.sum_sub_distrib]
    split
    · rfl
    · abel

/-- Cut inequality with the reference subtrees retained at the same boundary.
It permits premature stops at either parity. -/
theorem cut_bound (μ : Node → ℝ) (n : ℕ) (v : Node) :
    cutSum a admit stop (fun u => sign u * (raw u - μ u))
      (fun u => sign u * (count a u - reference a admit μ u)) n v ≤
    sign v * (count a v - reference a admit μ v) := by
  induction n generalizing v with
  | zero => exact le_rfl
  | succ n ih =>
    rw [cutSum]
    split
    · exact le_rfl
    · refine le_trans (add_le_add le_rfl
        (Finset.sum_le_sum (fun p _ => ih (child a v p)))) ?_
      rw [reference_step a admit μ v]
      have hs := signed_step a admit v
      simp only [mul_sub, Finset.sum_sub_distrib, sign_child, neg_mul,
        Finset.sum_neg_distrib, Finset.mul_sum] at hs ⊢
      linarith

/-- Only the aggregate early correction will need a lower bound. -/
def earlyGain (μ : Node → ℝ) (early : Node → Bool) (v : Node) : ℝ :=
  if early v then count a v - reference a admit μ v else 0

def goodCost (μ : Node → ℝ) (early good : Node → Bool) (cap : Node → ℕ) (v : Node) : ℝ :=
  if early v then 0 else if good v then depthLoss a admit μ (cap v) v else 0

/-- No descendant estimates are needed at the exceptional entries. -/
def badCost (μ : Node → ℝ) (early good : Node → Bool) (v : Node) : ℝ :=
  if early v then 0 else if good v then 0 else count a v + |reference a admit μ v|

theorem boundary_charge (μ : Node → ℝ) (early good : Node → Bool) (cap : Node → ℕ)
    (he : ∀ u, early u → Even u.path.length)
    (hg : ∀ u, good u → EndsBy a admit (cap u) u) (v : Node) :
    earlyGain a admit μ early v - goodCost a admit μ early good cap v -
      badCost a admit μ early good v ≤ sign v * (count a v - reference a admit μ v) := by
  by_cases h : early v
  · have hs : sign v = 1 := (he v h).neg_one_pow
    simp [earlyGain, goodCost, badCost, h, hs]
  by_cases g : good v
  · simpa [earlyGain, goodCost, badCost, h, g] using signed_depth_error a admit μ (hg v g)
  · simp only [earlyGain, goodCost, badCost, h, g, Bool.false_eq_true, ↓reduceIte, sub_zero, zero_sub]
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul, abs_sign, one_mul]
    have hc : 0 ≤ count a v := Nat.cast_nonneg _
    apply neg_le_neg
    simpa only [abs_of_nonneg hc] using abs_sub (count a v) (reference a admit μ v)

/-- Deterministic error accounting. The early correction is left signed,
the good entries pay one absolute discrepancy per depth, and all other
entries pay only their own count plus the absolute reference value. -/
theorem assembled_cut (μ : Node → ℝ) (early good : Node → Bool) (cap : Node → ℕ)
    (he : ∀ u, early u → Even u.path.length)
    (hg : ∀ u, good u → EndsBy a admit (cap u) u) (n : ℕ) (v : Node) :
    cutSum a admit stop 0 (earlyGain a admit μ early) n v -
      cutSum a admit stop (fun u => |raw u - μ u|) 0 n v -
      cutSum a admit stop 0 (goodCost a admit μ early good cap) n v -
      cutSum a admit stop 0 (badCost a admit μ early good) n v ≤
    sign v * (count a v - reference a admit μ v) := by
  refine le_trans ?_ (cut_bound a admit stop μ n v)
  rw [← cutSum_sub, ← cutSum_sub, ← cutSum_sub]
  refine cutSum_mono a admit stop ?_ ?_ n v
  · intro u
    simpa only [Pi.zero_apply, zero_sub, sub_zero, abs_mul, abs_sign, one_mul] using
      neg_abs_le (sign u * (raw u - μ u))
  · intro u
    simpa only [Pi.zero_apply, sub_zero] using boundary_charge a admit μ early good cap he hg u

/-- Three losses, each bounded by one quarter of the reference margin, leave
one quarter for survivors. The hypotheses use real sums on the actual cut. -/
theorem assembly_bound (μ : Node → ℝ) (early good : Node → Bool) (cap : Node → ℕ)
    (he : ∀ u, early u → Even u.path.length)
    (hg : ∀ u, good u → EndsBy a admit (cap u) u)
    {small x N : ℕ} (hx : small ≤ x) (n : ℕ) (budget : ℝ)
    (hmargin : 4 * budget ≤ reference a admit μ (root a small x N))
    (hearly : 0 ≤ cutSum a admit stop 0 (earlyGain a admit μ early) n (root a small x N))
    (hinside : cutSum a admit stop (fun u => |raw u - μ u|) 0 n (root a small x N) ≤ budget)
    (hgood : cutSum a admit stop 0 (goodCost a admit μ early good cap) n (root a small x N)
      ≤ budget)
    (hbad : cutSum a admit stop 0 (badCost a admit μ early good) n (root a small x N) ≤ budget) :
    budget ≤ ((survivors x N a).card : ℝ) := by
  have hs := assembled_cut a admit stop μ early good cap he hg n (root a small x N)
  have hsign : sign (root a small x N) = 1 := by simp [sign, root]
  rw [hsign, one_mul, count, alive_root a hx] at hs
  linarith

end PrimeCover.SieveTree
