/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.FrozenCoordinates

@[expose] public section

/-! # A quantitative sandwich for any member of a box cell

The nodes u and t attain the largest and smallest products in the
cell. The coordinate assignment always comes from v, including when
we test either of the two endpoint families.
-/

noncomputable section
namespace PrimeCover.SieveTree.Frozen
open Finset

variable {f : ℕ → ℕ} {N K m p : ℕ} {z ε ξ : ℝ} {u v t : Node}

def lengthRatio (N : ℕ) (v : Node) : ℝ := (N : ℝ) / v.path.prod

def lower (N : ℕ) (u : Node) : ℕ := ⌊lengthRatio N u⌋₊

def upper (N : ℕ) (t : Node) : ℕ := ⌈lengthRatio N t⌉₊

def rounding (ξ z : ℝ) : ℝ := 3 * ξ + 5 / w z

/-- Bounds shared by any pair and the two endpoints in a cell. -/
structure Bracket (f : ℕ → ℕ) (z ξ : ℝ) (K N : ℕ) (u v t : Node) : Prop where
  left : Included f z N u
  middle : Included f z N v
  right : Included f z N t
  left_primes : u.available = v.available
  right_primes : v.available = t.available
  left_parity : Even u.path.length ↔ Even v.path.length
  right_parity : Even v.path.length ↔ Even t.path.length
  left_le : v.path.prod ≤ u.path.prod
  right_le : t.path.prod ≤ v.path.prod
  width : (u.path.prod : ℝ) ≤ (1 + ξ) ^ 2 * t.path.prod
  initial : (K : ℝ) / 3 - 1 ≤ residual z t
  terminal : residual z t ≤ (K : ℝ) + 1
  lower_length : w z ^ 11 ≤ lengthRatio N u
  upper_length : lengthRatio N t ≤ w z ^ (K + 1)

theorem Bracket.moves (h : Bracket f z ξ K N u v t) (hz : LargeAt K z) (hξ : 0 ≤ ξ) :
    Move z ξ u v ∧ Move z ξ v t :=
  ⟨Move.from_products hξ hz (h.left.safe hz) (h.middle.safe hz) h.left_primes
    h.left_parity h.left_le (h.width.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.right_le) (sq_nonneg _))),
   Move.from_products hξ hz (h.middle.safe hz) (h.right.safe hz) h.right_primes
    h.right_parity h.right_le ((Nat.cast_le.mpr h.left_le).trans h.width)⟩

theorem Bracket.lengths (h : Bracket f z ξ K N u v t) (hz : LargeAt K z) :
    lengthRatio N u ≤ lengthRatio N v ∧ lengthRatio N v ≤ lengthRatio N t ∧
    lengthRatio N t ≤ (1 + ξ) ^ 2 * lengthRatio N u := by
  have hp : 0 < (t.path.prod : ℝ) := Nat.cast_pos.mpr (h.right.safe hz).prod_pos
  have hq : 0 < (v.path.prod : ℝ) := Nat.cast_pos.mpr (h.middle.safe hz).prod_pos
  have hr : 0 < (u.path.prod : ℝ) := Nat.cast_pos.mpr (h.left.safe hz).prod_pos
  refine ⟨div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq (Nat.cast_le.mpr h.left_le),
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp (Nat.cast_le.mpr h.right_le), ?_⟩
  unfold lengthRatio
  rw [← mul_div_assoc, div_le_div_iff₀ hp hr]
  calc
    _ ≤ (N : ℝ) * ((1 + ξ) ^ 2 * t.path.prod) :=
      mul_le_mul_of_nonneg_left h.width (Nat.cast_nonneg _)
    _ = _ := by ring

theorem Bracket.rounded (h : Bracket f z ξ K N u v t) (hz : LargeAt K z) :
    lower N u ≤ span N v.path.prod (rep f v.path.prod) ∧
    span N v.path.prod (rep f v.path.prod) ≤ upper N t := by
  have hrep := rep_spec f h.middle.squarefree
  obtain ⟨ha, hb⟩ := span_bounds (h.middle.safe hz).prod_pos hrep.pos hrep.upper N
  obtain ⟨h₁, h₂, _⟩ := h.lengths hz
  exact ⟨(Nat.floor_mono h₁).trans ha, hb.trans (Nat.ceil_mono h₂)⟩

theorem Bracket.interval (h : Bracket f z ξ K N u v t) (hz : LargeAt K z) :
    (lower N u : ℝ) ≤ lengthRatio N v ∧ lengthRatio N v ≤ upper N t := by
  obtain ⟨h₁, h₂, _⟩ := h.lengths hz
  exact ⟨(Nat.floor_le (show 0 ≤ lengthRatio N u by unfold lengthRatio; positivity)).trans h₁,
    h₂.trans (Nat.le_ceil _)⟩

theorem Bracket.size (h : Bracket f z ξ K N u v t) (hw : 2 ≤ w z) :
    w z ^ 10 ≤ (lower N u : ℝ) ∧ (upper N t : ℝ) ≤ w z ^ (K + 2) := by
  have hw' : 1 ≤ w z := by linarith
  have hpow (k : ℕ) : w z ^ k + 1 ≤ w z ^ (k + 1) := by
    rw [pow_succ]
    nlinarith [one_le_pow₀ hw' (n := k)]
  constructor
  · have hlt : lengthRatio N u < (lower N u : ℝ) + 1 := Nat.lt_floor_add_one _
    exact (le_of_add_le_add_right (((hpow 10).trans h.lower_length).trans hlt.le))
  · have hpos : 0 ≤ lengthRatio N t := by unfold lengthRatio; positivity
    have hlt : (upper N t : ℝ) < lengthRatio N t + 1 := Nat.ceil_lt_add_one hpos
    linarith [hpow (K + 1), h.upper_length]

theorem Bracket.ceiling (h : Bracket f z ξ K N u v t) (hz : LargeAt K z)
    (hw : 2 ≤ w z) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    (upper N t : ℝ) ≤ (1 + rounding ξ z) * lower N u := by
  have hpos : 0 ≤ lengthRatio N t := by unfold lengthRatio; positivity
  have hlt : (upper N t : ℝ) < lengthRatio N t + 1 := Nat.ceil_lt_add_one hpos
  have hfl : lengthRatio N u < (lower N u : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq : (1 + ξ) ^ 2 ≤ 1 + 3 * ξ := by nlinarith
  have hmul := mul_le_mul hsq hfl.le (by unfold lengthRatio; positivity) (by positivity)
  have hwpos := zero_lt_one.trans hz.one_lt_w
  have hden : w z ≤ (lower N u : ℝ) :=
    (le_self_pow₀ hz.one_lt_w.le (by decide : (10 : ℕ) ≠ 0)).trans (h.size hw).1
  have h5 : 5 ≤ (5 / w z) * lower N u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hwpos]
    linarith
  unfold rounding
  linarith [(h.lengths hz).2.2]

theorem prime_band (hi : Included f z N t) (hz : LargeAt K z)
    (hterm : residual z t ≤ (K : ℝ) + 1) (hp : p ∈ t.available) :
    p.Prime ∧ w z < (p : ℝ) ∧ (p : ℝ) ≤ w z ^ (K + 1) := by
  have hs := hi.safe hz
  have hpr := hi.available_prime hp
  have hw := zero_lt_one.trans hz.one_lt_w
  have hpow (q : ℕ) (hq : 0 < q) (he : exponent z q ≤ (K : ℝ) + 1) :
      (q : ℝ) ≤ w z ^ (K + 1) := by
    apply (Real.log_le_log_iff (Nat.cast_pos.mpr hq) (pow_pos hw _)).mp
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_le_iff₀ (Real.log_pos hz.one_lt_w)).mp he
  refine ⟨hpr, hs.large p hp, ?_⟩
  by_cases he : Even t.path.length
  · exact hpow p hpr.pos (by linarith [hs.room he p hp])
  cases hi with
  | base => simp [root] at he
  | @step x q hx hq =>
    have hn : Even x.path.length := by
      simpa [child, Nat.even_add_one] using he
    have hm := children_subset (admission z) x hq
    have hxq := (hx.safe hz).prime_pos hz.one_lt_w hm
    have hr := residual_child f hz.ref_pos (hx.safe hz).prod_pos hxq
    have hne : x.path ≠ [] := by
      intro hxnil
      cases hx with
      | base =>
        rw [residual_root] at hr
        linarith [hz.room, root_available_le hz hm]
      | step _ _ => simp [child] at hxnil
    have hle := (hx.safe hz).double hne hn q hm
    have hpq : p < q := (mem_filter.mp hp).2
    exact (Nat.cast_le.mpr hpq.le).trans (hpow q hxq (by linarith))

/-- The main term on the true modulus falls between the rounded targets. -/
theorem Bracket.targets (h : Bracket f z ξ K N u v t) (hz : LargeAt K z)
    (hw : 2 ≤ w z) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    0 ≤ (lower N u : ℝ) * V₀ z ∧
    (lower N u : ℝ) * V₀ z ≤ mass ((N : ℝ) * V₀ z) v ∧
    mass ((N : ℝ) * V₀ z) v ≤ (upper N t : ℝ) * V₀ z ∧
    (upper N t : ℝ) * V₀ z ≤ (1 + rounding ξ z) * ((lower N u : ℝ) * V₀ z) := by
  have hV := (V₀_pos z).le
  have hm : mass ((N : ℝ) * V₀ z) v = lengthRatio N v * V₀ z := by
    rw [mass, lengthRatio, div_mul_eq_mul_div]
  rw [hm, ← mul_assoc (1 + rounding ξ z)]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hV, mul_le_mul_of_nonneg_right (h.interval hz).1 hV,
    mul_le_mul_of_nonneg_right (h.interval hz).2 hV,
    mul_le_mul_of_nonneg_right (h.ceiling hz hw hξ hξ') hV⟩

/-- A frozen test evaluated at the actual pair v. The family and length
come from x and J respectively, and do not change with the tested pair. -/
def endpoint (f : ℕ → ℕ) (z ε : ℝ) (v x : Node) (J m : ℕ) : Prop :=
  Pass f (coord f v.path.prod) z ε x (mask (coord f v.path.prod) z J) ((J : ℝ) * V₀ z) m

def bound (K : ℕ) (ε ξ z : ℝ) : ℝ :=
  ((K : ℝ) + 2) * error ε (rounding ξ z) ξ (2 * ((K : ℝ) + 1)) z (K + 1)

theorem Bracket.reciprocal (h : Bracket f z ξ K N u v t) (hz : LargeAt K z) :
    primeSum v.available ≤ 2 * ((K : ℝ) + 1) := by
  rw [h.right_primes]
  exact band_reciprocal hz.one_lt_w K _ (fun _ hp => prime_band h.right hz h.terminal hp)

/-- One-depth sandwich with exact masks and integer rounding. -/
theorem Bracket.single (h : Bracket f z ξ K N u v t) (hz : LargeAt K z)
    (hw : 2 ≤ w z) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hε : 0 ≤ ε)
    (hlo : endpoint f z ε v u (lower N u) m)
    (hhi : endpoint f z ε v t (upper N t) m) :
    |depthTotal f (admission z) raw m v -
        mass ((N : ℝ) * V₀ z) v * harmonic f (admission z) m v| ≤
      error ε (rounding ξ z) ξ (2 * ((K : ℝ) + 1)) z m * mass ((N : ℝ) * V₀ z) v := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h.targets hz hw hξ hξ'
  obtain ⟨hm₁, hm₂⟩ := h.moves hz hξ
  obtain ⟨ha, hb⟩ := h.rounded hz
  have hwpos := zero_lt_one.trans hz.one_lt_w
  exact sandwich f _ hz hε (by unfold rounding; positivity) hξ (by linarith [Nat.cast_nonneg (α := ℝ) K])
    (h.reciprocal hz) hm₁ hm₂ h₀ h₁ h₂ h₃ (mask_mono _ _ ha) (mask_mono _ _ hb)
    (hits_eq h.middle hz m) hlo hhi

/-- All depths of the actual charge are controlled by the two frozen tests. -/
theorem Bracket.loss (h : Bracket f z ξ K N u v t) (hz : LargeAt K z)
    (hw : 2 ≤ w z) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hε : 0 ≤ ε)
    (hlo : ∀ m ≤ K + 1, endpoint f z ε v u (lower N u) m)
    (hhi : ∀ m ≤ K + 1, endpoint f z ε v t (upper N t) m) :
    depthLoss f (admission z) (mass ((N : ℝ) * V₀ z)) (K + 1) v ≤
      bound K ε ξ z * mass ((N : ℝ) * V₀ z) v := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h.targets hz hw hξ hξ'
  obtain ⟨hm₁, hm₂⟩ := h.moves hz hξ
  obtain ⟨ha, hb⟩ := h.rounded hz
  have hwpos := zero_lt_one.trans hz.one_lt_w
  exact depthLoss_le f _ hz hε (by unfold rounding; positivity) hξ (by linarith [Nat.cast_nonneg (α := ℝ) K])
    (h.reciprocal hz) hm₁ hm₂ _ h₀ h₁ h₂ h₃ (mask_mono _ _ ha) (mask_mono _ _ hb)
    (fun m _ => hits_eq h.middle hz m) hlo hhi

end PrimeCover.SieveTree.Frozen
