/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0

The product facts below adapt the conclusion of source_word_product_data in
OpenAI, OAI/NumberTheory/Jacobsthal/Primes/SourcePrimeProductData.lean,
revision fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. Here we prove the facts
directly by inserting the last chosen prime and track the exact points.
-/
module

public import PrimeCover.InteriorPaths
public import PrimeCover.HistoryBridge

@[expose] public section

/-! # Arithmetic of the expanded vertices and finite path transport -/
noncomputable section
open Filter
open scoped Classical
namespace PrimeCover.SieveTree

variable {f : ℕ → ℕ} {z : ℝ} {N K : ℕ} {u v : Node}
  {stop : Node → Bool} {leaf : Bool} {ps : List ℕ}

theorem Included.path_support (hv : Included f z N v) (hz : LargeAt K z)
    (hps : ps ∈ History.support z v) :
    v.path.reverse ++ ps ∈ History.support z (root f ⌊w z⌋₊ ⌊z⌋₊ N) := by
  induction hv generalizing ps with
  | base => exact hps
  | @step v p hv hp ih =>
    have hs := hv.safe hz
    have hp' := hs.prime_pos hz.one_lt_w (children_subset (admission z) v hp)
    have ht := (History.mem_support_cons f hz.ref_pos hs.prod_pos hp').mpr ⟨hp, hps⟩
    simpa only [child, List.reverse_cons, List.append_assoc, List.singleton_append] using ih ht

theorem Included.mem_prefixes (hv : Included f z N v) (hz : LargeAt K z) :
    v.path.reverse ∈ History.referencePrefixes (w z)
      (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w z⌋₊) true (initialGap z) := by
  have he : [] ∈ History.support z v := by
    simp [History.support, History.mem_referencePrefixes, History.admitted]
  have ht := hv.path_support hz he
  rw [List.append_nil, History.support, root_available_eq, residual_root] at ht
  have hs : History.side (root f ⌊w z⌋₊ ⌊z⌋₊ N) = true := by simp [History.side, root]
  rwa [hs] at ht

theorem Included.unused (hv : Included f z N v) {p : ℕ} (hp : p ∈ v.available) :
    p ∉ v.path.prod.primeFactors := by
  induction hv with
  | base => simp [root]
  | @step v q hv hq ih =>
    obtain ⟨hp', hlt⟩ := Finset.mem_filter.mp hp
    have hpr := hv.available_prime (children_subset (admission z) v hq)
    intro hm
    have hdiv := Nat.dvd_of_mem_primeFactors hm
    have hpq := (hv.available_prime hp').dvd_mul.mp hdiv
    rcases hpq with hd | hd
    · exact (ne_of_lt hlt) ((Nat.prime_dvd_prime_iff_eq (hv.available_prime hp') hpr).mp hd)
    · have hn : 0 < v.path.prod :=
        Nat.pos_of_ne_zero (fun he => (Nat.mem_primeFactors.mp hm).2.2 (by simp [child, he]))
      exact ih hp' (Nat.mem_primeFactors.mpr ⟨hv.available_prime hp', hd, hn.ne'⟩)

theorem Included.squarefree (hv : Included f z N v) : Squarefree v.path.prod := by
  induction hv with
  | base => simp [root]
  | @step v p hv hp ih =>
    have hmem := children_subset (admission z) v hp
    have hpr := hv.available_prime hmem
    have hcop := hpr.coprime_iff_not_dvd.mpr (fun hd =>
      hv.unused hmem (Nat.mem_primeFactors.mpr ⟨hpr,hd,ih.ne_zero⟩))
    exact (Nat.squarefree_mul hcop).mpr ⟨hpr.squarefree,ih⟩

theorem Included.large_factors (hv : Included f z N v) (hz : LargeAt K z) :
    ∀ p ∈ v.path.prod.primeFactors, w z < (p : ℝ) := by
  induction hv with
  | base => simp [root]
  | @step v q hv hq ih =>
    have hmem := children_subset (admission z) v hq
    have hpr := hv.available_prime hmem
    simp only [child, List.prod_cons, Nat.primeFactors_mul hpr.ne_zero hv.squarefree.ne_zero,
      hpr.primeFactors, Finset.mem_union, Finset.mem_singleton]
    rintro p (rfl | hp)
    · exact (hv.safe hz).large _ hmem
    · exact ih p hp

/-- One simultaneous hit class modulo d, with the small primes removed. -/
def modulusPoints (f : ℕ → ℕ) (z : ℝ) (N d : ℕ) : Finset ℕ :=
  (survivors ⌊w z⌋₊ N f).filter fun n =>
    ∀ p ∈ d.primeFactors, n ≡ f p [MOD p]

theorem Included.points_eq (hv : Included f z N v) :
    v.points = modulusPoints f z N v.path.prod := by
  induction hv with
  | base => simp [root, modulusPoints]
  | @step v p hv hp ih =>
    have hpr := hv.available_prime (children_subset (admission z) v hp)
    ext n
    simp only [child, List.prod_cons, ih, modulusPoints, Finset.mem_filter,
      Nat.primeFactors_mul hpr.ne_zero hv.squarefree.ne_zero, hpr.primeFactors,
      Finset.singleton_union, Finset.forall_mem_insert]
    exact and_assoc.trans (and_congr_right fun _ => and_comm)

namespace Interior

def wordGap (z : ℝ) (ps : List ℕ) : ℝ :=
  Real.log ((lengthAt 2 z : ℝ) / ps.prod) / Real.log (w z) + 1.99

@[simp] theorem wordGap_path (z : ℝ) (v : Node) :
    wordGap z v.path.reverse = residual z v := by
  simp only [wordGap, residual, List.prod_reverse]

theorem weight_eq (ps : List ℕ) :
    History.prefixWeight ps = 1 / (ps.prod : ℝ) := by
  induction ps with
  | nil => simp [History.prefixWeight]
  | cons p ps ih =>
    rw [History.prefixWeight, List.map_cons, List.prod_cons, ← History.prefixWeight, ih]
    rw [List.prod_cons, Nat.cast_mul, one_div, one_div, mul_inv]

/-- The dimension-one progression estimate, needed only once J ≥ w. -/
def InputSieve : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in atTop, ∀ (N d : ℕ) (f : ℕ → ℕ),
    0 < N → 0 < d → Squarefree d →
    (∀ p ∈ d.primeFactors, w z < (p : ℝ)) →
    1 ≤ Real.log ((N : ℝ) / d) / Real.log (w z) →
    |((modulusPoints f z N d).card : ℝ) / (((N : ℝ) / d) * V₀ z) - 1| ≤
      C * Real.exp (-(Real.log ((N : ℝ) / d) / Real.log (w z)) / 192)

/-- The occupation tail concerns only the original reference length.
There are no assignments, point sets or stopping rules in this estimate. -/
def InputTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ᶠ z : ℝ in atTop, ∀ F : Finset (List ℕ),
    F ⊆ History.referencePrefixes (w z) (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w z⌋₊)
      true (initialGap z) →
    (∀ ps ∈ F, L < wordGap z ps) →
    B z ^ 2 * (∑ ps ∈ F, History.prefixWeight ps * Real.exp (-(1/192) * wordGap z ps)) ≤ ε

end Interior
end PrimeCover.SieveTree
