/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.FrozenMarks

@[expose] public section

/-! # Forward words, full cells and extremal brackets

The root always uses the true count length N. The word alphabet and
the admissions use only the reference length. This distinction lets
a family of admitted words serve every exponent and every assignment.
-/

noncomputable section
namespace PrimeCover.SieveTree.Frozen
open Finset Filter Interior
open scoped Classical

variable {f : ℕ → ℕ} {N K p : ℕ} {a z ξ : ℝ} {v : Node} {ps : List ℕ}

def admissible (z : ℝ) : Finset (List ℕ) :=
  History.referencePrefixes (w z) (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w z⌋₊) true (initialGap z)

def restore (f : ℕ → ℕ) (z : ℝ) (N : ℕ) (ps : List ℕ) : Node :=
  ps.foldl (child f) (root f ⌊w z⌋₊ ⌊z⌋₊ N)

theorem fold_path (f : ℕ → ℕ) (ps : List ℕ) (v : Node) :
    (ps.foldl (child f) v).path = ps.reverse ++ v.path := by
  induction ps generalizing v with
  | nil => simp
  | cons p ps ih => simp [List.foldl_cons, ih, child]

@[simp] theorem restore_path (f : ℕ → ℕ) (z : ℝ) (N : ℕ) (ps : List ℕ) :
    (restore f z N ps).path = ps.reverse := by simp [restore, fold_path, root]

@[simp] theorem restore_prod (f : ℕ → ℕ) (z : ℝ) (N : ℕ) (ps : List ℕ) :
    (restore f z N ps).path.prod = ps.prod := by rw [restore_path, List.prod_reverse]

@[simp] theorem restore_gap (f : ℕ → ℕ) (z : ℝ) (N : ℕ) (ps : List ℕ) :
    residual z (restore f z N ps) = wordGap z ps := by rw [residual, wordGap, restore_prod]

theorem fold_included (hz : LargeAt K z) (hv : Included f z N v)
    (hps : ps ∈ History.support z v) :
    Included f z N (ps.foldl (child f) v) := by
  induction ps generalizing v with
  | nil => exact hv
  | cons p ps ih =>
    have hp := (History.mem_referencePrefixes.mp hps).2.1 p (List.mem_cons_self ..)
    have hs := hv.safe hz
    obtain ⟨h, ht⟩ := (History.mem_support_cons f hz.ref_pos hs.prod_pos
      (hs.prime_pos hz.one_lt_w hp)).mp hps
    exact ih (hv.step h) ht

theorem restore_included (f : ℕ → ℕ) (N : ℕ) (hz : LargeAt K z)
    (hps : ps ∈ admissible z) : Included f z N (restore f z N ps) := by
  apply fold_included hz Included.base
  rw [History.support, residual_root, root_available_eq]
  have hs : History.side (root f ⌊w z⌋₊ ⌊z⌋₊ N) = true := by simp [History.side, root]
  rwa [hs]

theorem available_ending (hv : Included f z N v) {tail : List ℕ} (h : v.path = p :: tail) :
    v.available = (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w z⌋₊).filter fun q => q < p := by
  induction hv generalizing p tail with
  | base => simp [root] at h
  | @step v r hv hr ih =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    change v.available.filter (fun q => q < r) = _
    cases hpath : v.path with
    | nil =>
      cases hv with
      | base => rw [root_available_eq]
      | step _ _ => simp [child] at hpath
    | cons s xs =>
      have hav := ih hpath
      have hr' := children_subset (admission z) v hr
      rw [hav] at hr' ⊢
      have hrs : r < s := (mem_filter.mp hr').2
      ext q
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hrs⟩, h.2⟩⟩

theorem length_le_reference (ha : 2 ≤ a) (hlog : 1 ≤ Real.log z) :
    lengthAt a z ≤ lengthAt 2 z := by
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_left (sq_nonneg _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog) _)
    (Real.rpow_le_rpow_of_exponent_le hlog ha)

theorem shift_nonneg (hz : LargeAt K z) (ha : 2 ≤ a) (hlog : 1 ≤ Real.log z)
    (hA : 0 < lengthAt a z) : 0 ≤ shift a z := by
  have hpos : 0 < (lengthAt a z : ℝ) := Nat.cast_pos.mpr hA
  have hone := (one_le_div hpos).mpr (Nat.cast_le.mpr (length_le_reference ha hlog))
  unfold shift
  exact add_nonneg (by norm_num) (div_nonneg (Real.log_nonneg hone) (Real.log_pos hz.one_lt_w).le)

/-- Every admitted word close enough to an entry has the required length. -/
theorem length_range (hz : LargeAt K z) (hK : 3 * (a + 12) ≤ (K : ℝ))
    (hA : 0 < lengthAt a z) (hshift : 0 ≤ shift a z ∧ shift a z ≤ a)
    (hps : ps ∈ admissible z)
    (hlo : (K : ℝ) / 3 - 1 ≤ wordGap z ps) (hhi : wordGap z ps ≤ (K : ℝ) + 1) :
    w z ^ 11 ≤ lengthRatio (lengthAt a z) (restore f z (lengthAt a z) ps) ∧
    lengthRatio (lengthAt a z) (restore f z (lengthAt a z) ps) ≤ w z ^ (K + 1) := by
  let v := restore f z (lengthAt a z) ps
  have hp := ((restore_included f (lengthAt a z) hz hps).safe hz).prod_pos
  have hw := zero_lt_one.trans hz.one_lt_w
  have hL : 0 < lengthRatio (lengthAt a z) v :=
    div_pos (Nat.cast_pos.mpr hA) (Nat.cast_pos.mpr hp)
  have h := residual_shift (v := v) hz.ref_pos hA hp
  rw [show residual z v = wordGap z ps from restore_gap ..] at h
  change wordGap z ps - Real.log (lengthRatio (lengthAt a z) v) / Real.log (w z) = shift a z at h
  constructor
  · apply (Real.log_le_log_iff (pow_pos hw 11) hL).mp
    rw [Real.log_pow]
    exact (le_div_iff₀ (Real.log_pos hz.one_lt_w)).mp (by norm_num; linarith [hshift.2])
  · apply (Real.log_le_log_iff hL (pow_pos hw (K + 1))).mp
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_le_iff₀ (Real.log_pos hz.one_lt_w)).mp (by linarith [hshift.1])

/-- Geometric assumptions on a single nonempty cell. The width is for
the product pq, so each of its two coordinates can vary by 1+ξ. -/
structure Cell (z ξ : ℝ) (K : ℕ) (F : Finset (List ℕ)) : Prop where
  nonempty : F.Nonempty
  admitted : F ⊆ admissible z
  common : ∃ p, ∀ ps ∈ F, ∃ pre, ps = pre ++ [p]
  length : ∀ ps ∈ F, ∀ qs ∈ F, ps.length = qs.length
  width : ∀ ps ∈ F, ∀ qs ∈ F, (ps.prod : ℝ) ≤ (1 + ξ) ^ 2 * qs.prod
  bounds : ∀ ps ∈ F, (K : ℝ) / 3 - 1 ≤ wordGap z ps ∧ wordGap z ps ≤ (K : ℝ) + 1

variable {F : Finset (List ℕ)}

theorem Cell.common_primes (h : Cell z ξ K F) (hz : LargeAt K z) (f : ℕ → ℕ) (N : ℕ) :
    ∀ ps ∈ F, ∀ qs ∈ F,
      (restore f z N ps).available = (restore f z N qs).available := by
  obtain ⟨p, hp⟩ := h.common
  have he (ps : List ℕ) (hps : ps ∈ F) :
      (restore f z N ps).available =
        (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w z⌋₊).filter fun q => q < p := by
    obtain ⟨pre, hpre⟩ := hp ps hps
    apply available_ending (tail := pre.reverse) (restore_included f N hz (h.admitted hps))
    rw [restore_path, hpre, List.reverse_append]
    rfl
  exact fun ps hps qs hqs => (he ps hps).trans (he qs hqs).symm

/-- Both endpoints are fixed throughout the cell. In particular their
choice does not depend on any prime class, test outcome or sampled set. -/
theorem Cell.brackets (h : Cell z ξ K F) (hz : LargeAt K z)
    (hK : 3 * (a + 12) ≤ (K : ℝ)) (hA : 0 < lengthAt a z)
    (hshift : 0 ≤ shift a z ∧ shift a z ≤ a) :
    ∃ lo ∈ F, ∃ hi ∈ F, ∀ f : ℕ → ℕ, ∀ ps ∈ F,
      Bracket f z ξ K (lengthAt a z) (restore f z (lengthAt a z) lo)
        (restore f z (lengthAt a z) ps) (restore f z (lengthAt a z) hi) := by
  obtain ⟨lo, hl, hlo⟩ := F.exists_max_image List.prod h.nonempty
  obtain ⟨hi, hr, hhi⟩ := F.exists_min_image List.prod h.nonempty
  refine ⟨lo, hl, hi, hr, ?_⟩
  intro f ps hps
  have hinc := fun qs (hq : qs ∈ F) => restore_included f (lengthAt a z) hz (h.admitted hq)
  have hpr := h.common_primes hz f (lengthAt a z)
  have hlen (qs) (hq : qs ∈ F) := length_range (f := f) hz hK hA hshift
    (h.admitted hq) (h.bounds qs hq).1 (h.bounds qs hq).2
  refine ⟨hinc lo hl, hinc ps hps, hinc hi hr, hpr lo hl ps hps, hpr ps hps hi hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, (hlen lo hl).1, (hlen hi hr).2⟩
  · simp only [restore_path, List.length_reverse, h.length lo hl ps hps]
  · simp only [restore_path, List.length_reverse, h.length ps hps hi hr]
  · simpa only [restore_prod] using hlo ps hps
  · simpa only [restore_prod] using hhi ps hps
  · simpa only [restore_prod] using h.width lo hl hi hr
  · rw [restore_gap]; exact (h.bounds hi hr).1
  · rw [restore_gap]; exact (h.bounds hi hr).2

theorem eventual_brackets (ha : 2 ≤ a) (hK : 3 * (a + 12) ≤ (K : ℝ)) :
    ∀ᶠ z : ℝ in atTop, ∀ ξ : ℝ, ∀ F : Finset (List ℕ), Cell z ξ K F →
      ∃ lo ∈ F, ∃ hi ∈ F, ∀ f : ℕ → ℕ, ∀ ps ∈ F,
        Bracket f z ξ K (lengthAt a z) (restore f z (lengthAt a z) lo)
          (restore f z (lengthAt a z) ps) (restore f z (lengthAt a z) hi) := by
  filter_upwards [eventually_LargeAt K, eventually_shift_le a,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with z hz hshift hlog
  intro ξ F h
  exact h.brackets hz hK hshift.1 ⟨shift_nonneg hz ha hlog hshift.1, hshift.2⟩

end PrimeCover.SieveTree.Frozen
