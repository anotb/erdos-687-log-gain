/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Envelope
public import PrimeCover.HistoryBridge

@[expose] public section

/-! # Freezing the descendant families, Section 4

A common last prime and parity leave the initial residual as the only
parameter affecting admission. At any recursive step, primes newly admitted
by the larger residual lie in a multiplicative interval of ratio at most
1 + ξ. Counting integers alone bounds their reciprocal sum by ξ + 1/w.
This suffices for the sandwich estimate, even without a uniform prime
number theorem on short intervals.
-/

noncomputable section
namespace PrimeCover.SieveTree.Frozen

open Finset

variable {z ξ W : ℝ} {u v : Node} {K : ℕ}

def primeSum (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

theorem primeSum_mono {P Q : Finset ℕ} (h : P ⊆ Q) : primeSum P ≤ primeSum Q :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem primeSum_narrow {P : Finset ℕ} {t : ℝ} (ht : 0 < t) (hξ : 0 ≤ ξ)
    (hl : ∀ p ∈ P, t < (p : ℝ))
    (hm : ∀ p ∈ P, ∀ q ∈ P, p ≤ q → (q : ℝ) ≤ (1 + ξ) * p) :
    primeSum P ≤ ξ + 1 / t := by
  rcases P.eq_empty_or_nonempty with rfl | he
  · simp only [primeSum, sum_empty]
    positivity
  let p := P.min' he
  let q := P.max' he
  have hp : p ∈ P := P.min'_mem he
  have hq : q ∈ P := P.max'_mem he
  have hpq : p ≤ q := P.min'_le _ hq
  have hp₀ := ht.trans (hl p hp)
  have hsub : P ⊆ Icc p q :=
    fun a ha => mem_Icc.mpr ⟨P.min'_le a ha, P.le_max' a ha⟩
  have hcard : (P.card : ℝ) ≤ (q : ℝ) + 1 - p := by
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    have hr := Nat.cast_le (α := ℝ) |>.mpr h
    rwa [Nat.cast_sub (hpq.trans (Nat.le_succ _)), Nat.cast_succ] at hr
  have hcount : (P.card : ℝ) ≤ ξ * p + 1 := by linarith [hm p hp q hq hpq]
  calc
    primeSum P ≤ ∑ _a ∈ P, 1 / (p : ℝ) := sum_le_sum fun a ha =>
      one_div_le_one_div_of_le hp₀ (Nat.cast_le.mpr (P.min'_le a ha))
    _ = (P.card : ℝ) / p := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (ξ * p + 1) / p := div_le_div_of_nonneg_right hcount hp₀.le
    _ = ξ + 1 / p := by rw [add_div, mul_div_cancel_right₀ _ hp₀.ne']
    _ ≤ ξ + 1 / t := add_le_add_right (one_div_le_one_div_of_le ht (hl p hp).le) _

/-- Structural data shared by two nodes, with a specified bound on the
movement of their residuals. The coordinate interval is handled separately. -/
structure Move (z ξ : ℝ) (u v : Node) : Prop where
  left : 0 < u.path.prod
  right : 0 < v.path.prod
  large : ∀ p ∈ u.available, w z < (p : ℝ)
  common : u.available = v.available
  parity : Even u.path.length ↔ Even v.path.length
  lower : residual z u ≤ residual z v
  width : (residual z v - residual z u) * Real.log (w z) ≤ 2 * Real.log (1 + ξ)

theorem Move.from_products (hξ : 0 ≤ ξ) (hz : LargeAt K z)
    (hu : Safe z u) (hv : Safe z v)
    (hP : u.available = v.available) (he : Even u.path.length ↔ Even v.path.length)
    (hle : v.path.prod ≤ u.path.prod)
    (hr : (u.path.prod : ℝ) ≤ (1 + ξ) ^ 2 * v.path.prod) :
    Move z ξ u v := by
  have hp : 0 < (u.path.prod : ℝ) := Nat.cast_pos.mpr hu.prod_pos
  have hq : 0 < (v.path.prod : ℝ) := Nat.cast_pos.mpr hv.prod_pos
  have hw := Real.log_pos hz.one_lt_w
  have hN : 0 < (lengthAt 2 z : ℝ) := Nat.cast_pos.mpr hz.ref_pos
  refine ⟨hu.prod_pos, hv.prod_pos, hu.large, hP, he, ?_, ?_⟩
  · exact add_le_add_left (div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hN hp)
        (div_le_div_of_nonneg_left hN.le hq (Nat.cast_le.mpr hle))) hw.le) _
  · have hb := Real.log_le_log hp hr
    rw [Real.log_mul (by positivity) hq.ne', Real.log_pow, Nat.cast_ofNat] at hb
    rw [residual, residual, add_sub_add_right_eq_sub, ← sub_div,
      div_mul_cancel₀ _ hw.ne', Real.log_div hN.ne' hp.ne', Real.log_div hN.ne' hq.ne']
    linarith

theorem Move.children_subset (h : Move z ξ u v) :
    children (admission z) u ⊆ children (admission z) v := by
  intro p hp
  rw [History.children_iff, History.childAdmitted] at hp ⊢
  refine ⟨h.common ▸ hp.1, hp.2.imp ?_ (fun hm => hm.trans (sub_le_sub_right h.lower _))⟩
  simpa only [History.side, decide_eq_true_eq] using h.parity.mp

theorem Move.step (h : Move z ξ u v) (hz : LargeAt K z) (f g : ℕ → ℕ)
    {p : ℕ} (hp : p ∈ u.available) :
    Move z ξ (child f u p) (child g v p) := by
  have hpos := Nat.cast_pos.mp ((zero_lt_one.trans hz.one_lt_w).trans (h.large _ hp))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [child, List.prod_cons] using Nat.mul_pos hpos h.left
  · simpa only [child, List.prod_cons] using Nat.mul_pos hpos h.right
  · exact fun q hq => h.large q (mem_filter.mp hq).1
  · simp only [child, h.common]
  · simpa only [child, List.length_cons, Nat.even_add_one] using not_congr h.parity
  · rw [residual_child f hz.ref_pos h.left hpos, residual_child g hz.ref_pos h.right hpos]
    exact sub_le_sub_right h.lower _
  · rw [residual_child f hz.ref_pos h.left hpos, residual_child g hz.ref_pos h.right hpos,
      sub_sub_sub_cancel_right]
    exact h.width

theorem Move.descent (h : Move z ξ u v) (hz : LargeAt K z) {f : ℕ → ℕ} (g : ℕ → ℕ)
    {ps : List ℕ} {u' : Node} (hd : Descent f z u ps u') :
    ∃ v', Descent g z v ps v' := by
  induction hd generalizing v with
  | nil => exact ⟨_, .nil _⟩
  | cons hp _ ih =>
    obtain ⟨v', ht⟩ := ih (h.step hz _ _ (SieveTree.children_subset _ _ hp))
    exact ⟨v', .cons (h.children_subset hp) ht⟩

theorem Move.family_mono (h : Move z ξ u v) (hz : LargeAt K z)
    (f g : ℕ → ℕ) (m : ℕ) :
    family f z m u ⊆ family g z m v := by
  intro T hT
  obtain ⟨ps, u', hu', hl, rfl⟩ := mem_family.mp hT
  obtain ⟨v', hv'⟩ := h.descent hz g hu'
  exact mem_family.mpr ⟨ps, v', hv', hl, rfl⟩

/-- The height threshold for an odd-to-even step. -/
def threshold (x : ℝ) : ℝ := x + H₀ x

theorem threshold_slope {x y : ℝ} (h : x ≤ y) :
    2 * (y - x) ≤ threshold y - threshold x := by
  unfold threshold H₀
  rcases max_choice (2 * x) (x + 2) with hx | hx <;>
    rw [hx] <;> linarith [le_max_left (2 * y) (y + 2), le_max_right (2 * y) (y + 2)]

theorem Move.new_bounds (h : Move z ξ u v) {p : ℕ}
    (hp : p ∈ children (admission z) v \ children (admission z) u) :
    p ∈ u.available ∧ residual z u < threshold (exponent z p) ∧
      threshold (exponent z p) ≤ residual z v := by
  obtain ⟨hv, hu⟩ := mem_sdiff.mp hp
  rw [History.children_iff, History.childAdmitted] at hv hu
  have ha : p ∈ u.available := h.common.symm ▸ hv.1
  have hfail := fun a => hu ⟨ha, a⟩
  have heven : History.side v ≠ true := by
    exact fun hh => hfail (.inl (decide_eq_true (h.parity.mpr (of_decide_eq_true hh))))
  have hpass := hv.2.resolve_left heven
  have hmiss := lt_of_not_ge fun h' => hfail (.inr h')
  unfold threshold H₀
  exact ⟨ha, by linarith, by linarith⟩

theorem Move.new_mass (h : Move z ξ u v) (hw : 1 < w z) (hξ : 0 ≤ ξ) :
    primeSum (children (admission z) v \ children (admission z) u) ≤ ξ + 1 / w z := by
  have hw₀ := zero_lt_one.trans hw
  have hw' := Real.log_pos hw
  refine primeSum_narrow hw₀ hξ (fun _ hp => h.large _ (h.new_bounds hp).1) ?_
  intro p hp q hq hpq
  obtain ⟨hp', hp₁, _⟩ := h.new_bounds hp
  obtain ⟨hq', _, hq₂⟩ := h.new_bounds hq
  have hp₀ := hw₀.trans (h.large p hp')
  have hq₀ := hw₀.trans (h.large q hq')
  have hxy : exponent z p ≤ exponent z q :=
    div_le_div_of_nonneg_right (Real.log_le_log hp₀ (Nat.cast_le.mpr hpq)) hw'.le
  have hsl := threshold_slope hxy
  have hgap : 2 * (exponent z q - exponent z p) ≤ residual z v - residual z u := by
    linarith
  have hlog := (mul_le_mul_of_nonneg_right hgap hw'.le).trans h.width
  rw [exponent, exponent, ← sub_div, mul_assoc, div_mul_cancel₀ _ hw'.ne'] at hlog
  apply (Real.log_le_log_iff hq₀ (by positivity)).mp
  rw [Real.log_mul (by positivity) hp₀.ne']
  linarith

theorem sum_over_primes {P : Finset ℕ} {X : ℝ} (F : ℕ → ℝ)
    (h : ∀ p ∈ P, F p ≤ X) :
    (∑ p ∈ P, F p / p) ≤ X * primeSum P := by
  rw [primeSum, mul_sum]
  exact sum_le_sum fun p hp => by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (h p hp) (Nat.cast_nonneg p)

theorem child_sum_le (f : ℕ → ℕ) (v : Node) (p : ℕ) :
    primeSum (child f v p).available ≤ primeSum v.available :=
  primeSum_mono (filter_subset _ _)

theorem harmonic_le (f : ℕ → ℕ) (z : ℝ) (m : ℕ) (hW₀ : 0 ≤ W)
    (hW : primeSum v.available ≤ W) :
    harmonic f (admission z) m v ≤ W ^ m := by
  induction m generalizing v with
  | zero => simp [harmonic]
  | succ m ih =>
    rw [harmonic, pow_succ]
    exact (sum_over_primes _ (fun p _ => ih ((child_sum_le f v p).trans hW))).trans
      (mul_le_mul_of_nonneg_left ((primeSum_mono (SieveTree.children_subset _ _)).trans hW)
        (pow_nonneg hW₀ _))

theorem Move.harmonic_mono (h : Move z ξ u v) (hz : LargeAt K z)
    (f g : ℕ → ℕ) (m : ℕ) :
    harmonic f (admission z) m u ≤ harmonic g (admission z) m v := by
  rw [← family_harmonic f z m u h.left, ← family_harmonic g z m v h.right]
  exact sum_le_sum_of_subset_of_nonneg (h.family_mono hz f g m) fun _ _ _ =>
    div_nonneg zero_le_one (prod_nonneg fun _ _ => Nat.cast_nonneg _)

/-- Loss from the first failing admission is controlled by a narrow sum
at that step and unrestricted sums at every other step. -/
theorem Move.harmonic_gap (h : Move z ξ u v) (hz : LargeAt K z) (hξ : 0 ≤ ξ)
    (hW₀ : 1 ≤ W) (hW : primeSum v.available ≤ W)
    (f g : ℕ → ℕ) (m : ℕ) :
    harmonic g (admission z) m v - harmonic f (admission z) m u ≤
      (m : ℝ) * (ξ + 1 / w z) * W ^ m := by
  have hw₀ := zero_lt_one.trans hz.one_lt_w
  have hw : 0 ≤ W := zero_le_one.trans hW₀
  induction m generalizing u v with
  | zero => simp [harmonic]
  | succ m ih =>
    let C := children (admission z) u
    let D := children (admission z) v
    let a : ℕ → ℝ := fun p => harmonic f (admission z) m (child f u p)
    let b : ℕ → ℝ := fun p => harmonic g (admission z) m (child g v p)
    have hCD : C ⊆ D := h.children_subset
    have hCW := (primeSum_mono hCD).trans ((primeSum_mono (SieveTree.children_subset _ _)).trans hW)
    have hnew : (∑ p ∈ D \ C, b p / p) ≤ W ^ m * (ξ + 1 / w z) :=
      (sum_over_primes _ fun p _ =>
        harmonic_le g z m hw ((child_sum_le g v p).trans hW)).trans
          (mul_le_mul_of_nonneg_left (h.new_mass hz.one_lt_w hξ) (pow_nonneg hw _))
    have hdiff : (∑ p ∈ C, (b p - a p) / p) ≤ (m : ℝ) * (ξ + 1 / w z) * W ^ m * W :=
      (sum_over_primes _ fun p hp =>
        ih (h.step hz f g (SieveTree.children_subset _ _ hp))
          ((child_sum_le g v p).trans hW)).trans
          (mul_le_mul_of_nonneg_left hCW (by positivity))
    have hpos : 0 ≤ W ^ m * (ξ + 1 / w z) := by positivity
    calc
      _ = (∑ p ∈ D \ C, b p / p) + ∑ p ∈ C, (b p - a p) / p := by
        change (∑ p ∈ D, b p / p) - (∑ p ∈ C, a p / p) = _
        rw [sum_sdiff_eq_sub hCD]
        simp only [sub_div, sum_sub_distrib]
        ring
      _ ≤ W ^ m * (ξ + 1 / w z) * W + (m : ℝ) * (ξ + 1 / w z) * W ^ m * W :=
        add_le_add (hnew.trans (le_mul_of_one_le_right hpos hW₀)) hdiff
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

end PrimeCover.SieveTree.Frozen
