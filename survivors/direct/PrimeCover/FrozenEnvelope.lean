/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.FrozenBracket

@[expose] public section

/-! # Envelope for the largest family on the shortest rounded interval

The harmless room of 4 in the freely chosen parameter K permits use of
the entry residual bound at K - 4 throughout the box.
-/

noncomputable section
namespace PrimeCover.SieveTree.Frozen
open Finset Filter

variable {f : ℕ → ℕ} {N K m : ℕ} {a z ξ : ℝ} {u v t x : Node} {ps : List ℕ}

theorem Bracket.nonempty (h : Bracket f z ξ K N u v t) (hz : LargeAt K z) : t.path ≠ [] := by
  intro hnil
  have hB : 0 < B z := div_pos (Real.log_pos hz.one_lt) (Real.log_pos hz.one_lt_w)
  have ht := h.terminal
  have he : residual z t = initialGap z := by simp [residual, initialGap, hnil]
  linarith [hz.room]

theorem Bracket.shrink (h : Bracket f z ξ K N u v t) (hz : LargeAt K z)
    (hw : 8 ≤ w z) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    lengthRatio N t ≤ w z * lower N u := by
  have hw' := zero_lt_one.trans hz.one_lt_w
  have hround : 1 + rounding ξ z ≤ w z := by
    have h5 : 5 / w z ≤ 1 := (div_le_iff₀ hw').mpr (by linarith)
    unfold rounding
    linarith
  exact (Nat.le_ceil _).trans ((h.ceiling hz (by linarith) hξ hξ').trans
    (mul_le_mul_of_nonneg_right hround (Nat.cast_nonneg _)))

theorem Bracket.residual (h : Bracket f z ξ K N u v t) (hz : LargeAt K z)
    (hK : 12 * (9 : ℝ) ^ a + 4 ≤ K) (hd : Descent f z t ps x) :
    a + 1 - SieveTree.residual z x ≤ (ps.length : ℝ) / 4 := by
  have h4 : 4 ≤ K := by
    have h4' : (4 : ℝ) ≤ K := by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 9) a]
    exact_mod_cast h4'
  have hcast : ((K - 4 : ℕ) : ℝ) = (K : ℝ) - 4 := by rw [Nat.cast_sub h4]; norm_num
  have hz' : LargeAt (K - 4) z := ⟨hz.one_lt, hz.one_lt_w, hz.ref_pos, by linarith [hz.room]⟩
  exact hd.residual_bound hz' (h.right.safe hz) (h.nonempty hz) (by linarith)
    (by linarith [h.initial])

theorem Bracket.path_bound (h : Bracket f z ξ K (lengthAt a z) u v t)
    (hz : LargeAt K z) (hw : 8 ≤ w z) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (hK : 12 * (9 : ℝ) ^ a + 4 ≤ K) (hA : 0 < lengthAt a z) (hE : shift a z ≤ a)
    (hd : Descent f z t ps x) :
    (ps.prod : ℝ) ≤ (lower (lengthAt a z) u : ℝ) * w z ^ ((ps.length : ℝ) / 4) := by
  have hs := h.right.safe hz
  have hx := hd.safe hz hs
  have hw' := zero_lt_one.trans hz.one_lt_w
  have hN : 0 < (lengthAt a z : ℝ) := Nat.cast_pos.mpr hA
  have hP : 0 < (x.path.prod : ℝ) := Nat.cast_pos.mpr hx.prod_pos
  have hL := div_pos hN hP
  have hpow := Real.rpow_pos_of_pos hw' ((ps.length : ℝ) / 4)
  have hb : 1 - (ps.length : ℝ) / 4 ≤
      Real.log ((lengthAt a z : ℝ) / x.path.prod) / Real.log (w z) := by
    linarith [h.residual hz hK hd, residual_shift (v := x) hz.ref_pos hA hx.prod_pos]
  have hmul : w z ≤ ((lengthAt a z : ℝ) / x.path.prod) * w z ^ ((ps.length : ℝ) / 4) := by
    apply (Real.log_le_log_iff hw' (mul_pos hL hpow)).mp
    rw [Real.log_mul hL.ne' hpow.ne', Real.log_rpow hw']
    linarith [(le_div_iff₀ (Real.log_pos hz.one_lt_w)).mp hb]
  have hmid : w z * ps.prod ≤
      lengthRatio (lengthAt a z) t * w z ^ ((ps.length : ℝ) / 4) := by
    unfold lengthRatio
    rw [div_mul_eq_mul_div, le_div_iff₀ hP, hd.prod_path, Nat.cast_mul] at hmul
    rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hs.prod_pos)]
    convert hmul using 1
    ring
  apply le_of_mul_le_mul_left _ hw'
  rw [← mul_assoc]
  exact hmid.trans (mul_le_mul_of_nonneg_right (h.shrink hz hw hξ hξ') hpow.le)

-- The list comparison also used in the ordinary entry envelope.
private theorem sublist_prod {xs ys : List ℕ} (h : xs.Sublist ys)
    (hs : ys.Pairwise (· > ·)) : xs.prod ≤ (ys.take xs.length).prod := by
  induction ys generalizing xs with
  | nil =>
    have hx := h.length_le
    simp at hx
    simp [hx]
  | cons y ys ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      obtain ⟨hl, hr⟩ := List.pairwise_cons.mp hs
      have hxy : x ≤ y := by
        rcases List.mem_cons.mp (h.subset List.mem_cons_self) with rfl | hx
        · exact le_rfl
        · exact (hl x hx).le
      simp only [List.length_cons, List.take_succ_cons, List.prod_cons]
      exact Nat.mul_le_mul hxy (ih h.tail hr)

theorem Bracket.subset_bound (h : Bracket f z ξ K (lengthAt a z) u v t)
    (hz : LargeAt K z) (hw : 8 ≤ w z) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (hK : 12 * (9 : ℝ) ^ a + 4 ≤ K) (hA : 0 < lengthAt a z) (hE : shift a z ≤ a)
    (hd : Descent f z t ps x) (U : Finset ℕ) (hU : U ⊆ ps.toFinset) :
    (∏ q ∈ U, (q : ℝ)) ≤ (lower (lengthAt a z) u : ℝ) * w z ^ ((U.card : ℝ) / 4) := by
  let xs := ps.filter (fun q => decide (q ∈ U))
  have hs : xs.Sublist ps := List.filter_sublist
  have hnd := (hd.decreasing.sublist hs).nodup
  have hx : xs.toFinset = U := by
    ext q
    simp only [xs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hq => ⟨List.mem_toFinset.mp (hU hq), hq⟩⟩
  obtain ⟨y, hy⟩ := hd.prefix xs.length
  have hlen : (ps.take xs.length).length = xs.length := by
    rw [List.length_take, min_eq_left hs.length_le]
  have hb := h.path_bound hz hw hξ hξ' hK hA hE hy
  rw [hlen] at hb
  rw [← hx, List.toFinset_card_of_nodup hnd, ← Nat.cast_prod, List.prod_toFinset _ hnd]
  rw [show (fun i : ℕ => i) = id by rfl, List.map_id]
  exact (Nat.cast_le.mpr (sublist_prod hs hd.decreasing)).trans hb

/-- Hypotheses for the sampled-family estimates, with the length and
the full available prime set fixed independently of the tested pair. -/
structure Ready (z : ℝ) (K J m : ℕ) (E : Finset ℕ) (F : Finset (Finset ℕ)) : Prop where
  length_min : w z ^ 10 ≤ (J : ℝ)
  length_max : (J : ℝ) ≤ w z ^ (K + 2)
  band : ∀ p ∈ E, p.Prime ∧ w z < (p : ℝ) ∧ (p : ℝ) ≤ w z ^ (K + 1)
  subset : ∀ T ∈ F, T ⊆ E
  card : ∀ T ∈ F, T.card = m
  envelope : ∀ T ∈ F, ∀ U ⊆ T, Sampling.modulusProd U ≤ J * w z ^ ((U.card : ℝ) / 4)

theorem Bracket.ready (h : Bracket f z ξ K (lengthAt a z) u v t)
    (hz : LargeAt K z) (hw : 8 ≤ w z) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (hK : 12 * (9 : ℝ) ^ a + 4 ≤ K) (hA : 0 < lengthAt a z) (hE : shift a z ≤ a)
    (m : ℕ) {J : ℕ} {F : Finset (Finset ℕ)}
    (hF : F ⊆ family f z m t)
    (hl : lower (lengthAt a z) u ≤ J) (hr : J ≤ upper (lengthAt a z) t) :
    Ready z K J m t.available F := by
  obtain ⟨h₁, h₂⟩ := h.size (by linarith)
  refine ⟨h₁.trans (Nat.cast_le.mpr hl), (Nat.cast_le.mpr hr).trans h₂,
    fun _ hp => prime_band h.right hz h.terminal hp, ?_, fun _ hT => family_card (hF hT), ?_⟩
  · intro T hT
    obtain ⟨ps, y, hy, _, rfl⟩ := mem_family.mp (hF hT)
    exact fun p hp => hy.available p (List.mem_toFinset.mp hp)
  · intro T hT U hU
    obtain ⟨ps, y, hy, _, rfl⟩ := mem_family.mp (hF hT)
    exact (h.subset_bound hz hw hξ hξ' hK hA hE hy U hU).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
        (Real.rpow_nonneg (zero_le_one.trans hz.one_lt_w.le) _))

theorem Bracket.both (h : Bracket f z ξ K (lengthAt a z) u v t)
    (hz : LargeAt K z) (hw : 8 ≤ w z) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (hK : 12 * (9 : ℝ) ^ a + 4 ≤ K) (hA : 0 < lengthAt a z) (hE : shift a z ≤ a)
    (m : ℕ) :
    Ready z K (lower (lengthAt a z) u) m u.available (family f z m u) ∧
    Ready z K (upper (lengthAt a z) t) m t.available (family f z m t) := by
  obtain ⟨h₁, h₂⟩ := h.moves hz hξ
  have hm := (h₁.family_mono hz f f m).trans (h₂.family_mono hz f f m)
  have hj := (h.rounded hz).1.trans (h.rounded hz).2
  rw [h.left_primes, h.right_primes]
  exact ⟨h.ready hz hw hξ hξ' hK hA hE m hm le_rfl hj,
    h.ready hz hw hξ hξ' hK hA hE m (Subset.refl _) hj le_rfl⟩

end PrimeCover.SieveTree.Frozen
