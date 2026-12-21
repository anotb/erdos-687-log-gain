/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0

The finite prefix definitions and the proof of mem_decreasingPrefixes adapt
OpenAI's Primes/HighPrimeRemoval.lean and Estimates/ReferenceWeightedQuadrature.lean
in OAI/NumberTheory/Jacobsthal, revision fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb.
The local side convention uses true for even depth. The proof below matches
the support of the prefix expansion directly with the actual P006 subtrees.
-/
module

public import PrimeCover.Reduction
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! # Exact identification of the finite reference polynomial

The local path is a reversed list. The reference sum uses forward, strictly
decreasing lists with an alternating sign and a reciprocal-product weight.
We identify the two expansions at every admissible vertex, keeping the two
length parameters separate. At the root the cutoff is inclusive at the top.
-/

noncomputable section
open Filter
namespace PrimeCover.SieveTree

theorem primesUpTo_eq_primesLE (x : ℕ) :
    primesUpTo x = Nat.primesLE x := by
  ext p
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩

theorem root_available_eq (f : ℕ → ℕ) (z : ℝ) (N : ℕ) :
    (root f ⌊w z⌋₊ ⌊z⌋₊ N).available =
      Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w z⌋₊ := by
  ext p
  simp only [root, primesUpTo_eq_primesLE, Finset.mem_filter, Nat.mem_primesLE,
    Finset.mem_sdiff]
  exact ⟨fun h => ⟨h.1, fun g => (not_le_of_gt h.2) g.1⟩,
    fun h => ⟨h.1, lt_of_not_ge fun g => h.2 ⟨g, h.1.2⟩⟩⟩

theorem referenceLength_eq (z : ℝ) :
    lengthAt 2 z = ⌊z ^ 2 / (Real.log z) ^ 2⌋₊ := by
  rw [lengthAt, scale, Real.rpow_two]

theorem root_gap_eq (z : ℝ) :
    initialGap z =
      Real.log (⌊z ^ 2 / (Real.log z) ^ 2⌋₊ : ℝ) / Real.log (w z) - (1 : ℝ) / 100 + 2 := by
  rw [initialGap, referenceLength_eq]
  ring

namespace History

/-- True at even depth, false at odd depth. -/
def side (v : Node) : Bool := decide (Even v.path.length)

theorem side_child (f : ℕ → ℕ) (v : Node) (p : ℕ) :
    side (child f v p) = !side v := by
  simp only [side, child, List.length_cons, Nat.even_add_one, decide_not]

def childAdmitted (i : Bool) (r x : ℝ) : Prop :=
  i = true ∨ max (2 * x) (x + 2) ≤ r - x

def admitted (t : ℝ) : Bool → ℝ → List ℕ → Prop
  | _, _, [] => True
  | i, r, p :: ps =>
    childAdmitted i r (Real.log p / Real.log t) ∧
      admitted t (!i) (r - Real.log p / Real.log t) ps

def decreasingPrefixes (P : Finset ℕ) : Finset (List ℕ) :=
  P.powerset.image fun T => T.sort (· ≥ ·)

def prefixWeight (ps : List ℕ) : ℝ := (ps.map (fun p : ℕ => (p : ℝ)⁻¹)).prod

def referencePrefixes (t : ℝ) (P : Finset ℕ) (i : Bool) (r : ℝ) : Finset (List ℕ) := by
  classical
  exact (decreasingPrefixes P).filter (admitted t i r)

def referencePolynomial (t : ℝ) (P : Finset ℕ) (i : Bool) (r : ℝ) : ℝ :=
  ∑ ps ∈ referencePrefixes t P i r, (-1 : ℝ) ^ ps.length * prefixWeight ps

lemma mem_decreasingPrefixes {P : Finset ℕ} {ps : List ℕ} :
    ps ∈ decreasingPrefixes P ↔ ps.Pairwise (· > ·) ∧ ∀ p ∈ ps, p ∈ P := by
  constructor
  · intro h
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
    refine ⟨T.sortedGT_sort.pairwise, ?_⟩
    intro p hp
    exact Finset.mem_powerset.mp hT (by simpa using hp)
  · rintro ⟨hpair, hmem⟩
    have hn : ps.Nodup := hpair.imp fun h => ne_of_gt h
    have hge : ps.Pairwise (· ≥ ·) := hpair.imp fun h => le_of_lt h
    refine Finset.mem_image.mpr
      ⟨ps.toFinset, Finset.mem_powerset.mpr ?_, (List.toFinset_sort (· ≥ ·) hn).mpr hge⟩
    exact fun p hp => hmem p (List.mem_toFinset.mp hp)

theorem mem_referencePrefixes {t r : ℝ} {i : Bool} {P : Finset ℕ} {ps : List ℕ} :
    ps ∈ referencePrefixes t P i r ↔
      ps.Pairwise (· > ·) ∧ (∀ p ∈ ps, p ∈ P) ∧ admitted t i r ps := by
  classical
  simp only [referencePrefixes, Finset.mem_filter, mem_decreasingPrefixes, and_assoc]

theorem children_iff {z : ℝ} {p : ℕ} {v : Node} :
    p ∈ children (admission z) v ↔
      p ∈ v.available ∧ childAdmitted (side v) (residual z v) (exponent z p) := by
  by_cases hv : Even v.path.length <;>
    simp [children, admission, childAdmitted, side, hv, H₀]

/-- Prefixes with their original (forward) ordering, from an arbitrary node. -/
def support (z : ℝ) (v : Node) : Finset (List ℕ) :=
  referencePrefixes (w z) v.available (side v) (residual z v)

theorem mem_support_cons (f : ℕ → ℕ) {z : ℝ} {v : Node} {p : ℕ} {ps : List ℕ}
    (hn : 0 < lengthAt 2 z) (hv : 0 < v.path.prod) (hp : 0 < p) :
    p :: ps ∈ support z v ↔
      p ∈ children (admission z) v ∧ ps ∈ support z (child f v p) := by
  rw [support, support, mem_referencePrefixes, mem_referencePrefixes,
    List.pairwise_cons, List.forall_mem_cons, admitted, children_iff, side_child,
    residual_child f hn hv hp]
  constructor
  · rintro ⟨⟨hlt, hpair⟩, ⟨hp, hmem⟩, hg, htail⟩
    exact ⟨⟨hp, hg⟩, hpair, fun q hq => Finset.mem_filter.mpr ⟨hmem q hq, hlt q hq⟩, htail⟩
  · rintro ⟨⟨hp, hg⟩, hpair, hmem, htail⟩
    exact ⟨⟨fun q hq => (Finset.mem_filter.mp (hmem q hq)).2, hpair⟩,
      ⟨hp, fun q hq => (Finset.mem_filter.mp (hmem q hq)).1⟩, hg, htail⟩

def branch (f : ℕ → ℕ) (z : ℝ) (v : Node) (p : ℕ) : Finset (List ℕ) :=
  (support z (child f v p)).image (List.cons p)

/-- Admissible lists split disjointly by their first prime. -/
theorem support_partition (f : ℕ → ℕ) {z : ℝ} {v : Node} (hn : 0 < lengthAt 2 z)
    (hv : 0 < v.path.prod) (hpos : ∀ p ∈ v.available, 0 < p) :
    support z v = insert [] ((children (admission z) v).biUnion (branch f z v)) := by
  ext ps
  cases ps with
  | nil => simp [support, mem_referencePrefixes, admitted]
  | cons p ps =>
    rw [Finset.mem_insert, or_iff_right (List.cons_ne_nil _ _), Finset.mem_biUnion]
    constructor
    · intro h
      have hp := (mem_referencePrefixes.mp h).2.1 p (List.mem_cons_self ..)
      obtain ⟨hch, htail⟩ := (mem_support_cons f hn hv (hpos p hp)).mp h
      exact ⟨p, hch, Finset.mem_image.mpr ⟨ps, htail, rfl⟩⟩
    · rintro ⟨q, hq, hmem⟩
      obtain ⟨tail, ht, hea⟩ := Finset.mem_image.mp hmem
      obtain ⟨rfl, rfl⟩ := List.cons.inj hea
      exact (mem_support_cons f hn hv (hpos q (children_subset _ _ hq))).mpr ⟨hq, ht⟩

theorem branch_disjoint (f : ℕ → ℕ) (z : ℝ) (v : Node) (P : Finset ℕ) :
    (P : Set ℕ).PairwiseDisjoint (branch f z v) := by
  intro p _ q _ hne
  apply Finset.disjoint_left.mpr
  intro ps hp hq
  obtain ⟨_, _, ep⟩ := Finset.mem_image.mp hp
  obtain ⟨_, _, eq⟩ := Finset.mem_image.mp hq
  exact hne (List.cons.inj (ep.trans eq.symm)).1

theorem signed_step (f : ℕ → ℕ) {z : ℝ} {v : Node} (hn : 0 < lengthAt 2 z)
    (hv : 0 < v.path.prod) (hpos : ∀ p ∈ v.available, 0 < p) :
    (∑ ps ∈ support z v, (-1 : ℝ) ^ ps.length * prefixWeight ps) =
      1 - ∑ p ∈ children (admission z) v,
        (∑ ps ∈ support z (child f v p), (-1 : ℝ) ^ ps.length * prefixWeight ps) / p := by
  rw [support_partition f hn hv hpos, Finset.sum_insert (by simp [branch]),
    Finset.sum_biUnion (branch_disjoint f z v _), sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp [prefixWeight]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [branch, Finset.sum_image (fun _ _ _ _ he => (List.cons.inj he).2),
    div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro ps _
  rw [List.length_cons, pow_succ, prefixWeight, List.map_cons, List.prod_cons, prefixWeight]
  ring

/-- Exact equality at every vertex, including all non-root points of a cut.
The only conditions are nonvanishing of the reference length, path product
and available primes. In particular the interval used to count may be empty. -/
theorem polynomial_eq (f : ℕ → ℕ) {z : ℝ} {v : Node} (hn : 0 < lengthAt 2 z)
    (hv : 0 < v.path.prod) (hpos : ∀ p ∈ v.available, 0 < p) :
    polynomial f (admission z) v =
      referencePolynomial (w z) v.available (side v) (residual z v) := by
  suffices ∀ n : ℕ, v.available.card < n →
      polynomial f (admission z) v =
      referencePolynomial (w z) v.available (side v) (residual z v) from
    this _ (Nat.lt_succ_self _)
  intro n
  induction n generalizing v with
  | zero => exact fun h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro h
    change polynomial f (admission z) v =
      ∑ ps ∈ support z v, (-1 : ℝ) ^ ps.length * prefixWeight ps
    rw [polynomial_step, signed_step f hn hv hpos]
    refine congrArg (fun u : ℝ => 1 - u) (Finset.sum_congr rfl ?_)
    intro p hp
    have hp₀ := hpos p (children_subset _ _ hp)
    have hprod : 0 < (child f v p).path.prod := by
      simpa only [child, List.prod_cons] using Nat.mul_pos hp₀ hv
    have hlegal : ∀ q ∈ (child f v p).available, 0 < q :=
      fun q hq => hpos q (Finset.mem_filter.mp hq).1
    have hlt : (child f v p).available.card < n :=
      lt_of_lt_of_le (available_lt f _ hp) (Nat.lt_succ_iff.mp h)
    rw [ih hprod hlegal hlt]
    rfl

/-- Use the same closed upper cutoff, strict lower cutoff, and initial gap
as the source reference. The P006 counting length need not be the source length. -/
theorem root_polynomial_eq (f : ℕ → ℕ) (N : ℕ) {z : ℝ} (hn : 0 < lengthAt 2 z) :
    polynomial f (admission z) (root f ⌊w z⌋₊ ⌊z⌋₊ N) =
      referencePolynomial (w z) (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w z⌋₊) true
        (Real.log (⌊z ^ 2 / (Real.log z) ^ 2⌋₊ : ℝ) / Real.log (w z) - (1 : ℝ) / 100 + 2) := by
  have hA : ∀ p ∈ (root f ⌊w z⌋₊ ⌊z⌋₊ N).available, 0 < p :=
    fun _ hp => ((Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 : Nat.Prime _).pos
  rw [polynomial_eq f hn (by simp [root]) hA, residual_root, root_gap_eq, root_available_eq]
  simp [side, root]

/-- The normalization at exponent two is independent of the floor at
the shorter counting length. The proof needs no positivity assumption on c. -/
theorem margin_of_bound (c : ℝ)
    (h : ∀ᶠ z : ℝ in atTop, 4 * c ≤ (B z)^2 *
      referencePolynomial (w z) (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w z⌋₊) true
        (Real.log (⌊z ^ 2 / (Real.log z) ^ 2⌋₊ : ℝ) / Real.log (w z) - (1 : ℝ) / 100 + 2)) :
    ReferenceMargin c := by
  unfold ReferenceMargin
  filter_upwards [h, eventually_LargeAt 0] with z hz hL
  rw [root_polynomial_eq _ _ hL.ref_pos]
  have hB : 0 < B z := div_pos (Real.log_pos hL.one_lt) (Real.log_pos hL.one_lt_w)
  apply (div_le_iff₀ (pow_pos hB 2)).mpr
  rwa [mul_comm _ (B z ^ 2)]

end History

end PrimeCover.SieveTree
