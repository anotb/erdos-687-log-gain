/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusPoint

@[expose] public section

/-! # Frozen endpoints and observable tests across a full rectangle -/
noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus
open Sampling SieveTree SieveTree.Frozen SieveTree.Boxes
open scoped Classical

abbrev TestIndex (K : ℕ) := Bool × Fin (K+2)

/-- The two endpoints may depend on q but not p. The same two rational
lists will be used for every q, endpoint, depth and observed pin. -/
structure Window (K : ℕ) (a z ξ α : ℝ) (f : ℕ → ℕ) (U : Box) where
  P : Finset ℕ
  Q : Finset ℕ
  word : ℕ → ℕ → Word
  rect : Rectangle z ξ K U P Q word
  R : ℝ
  V : ℝ
  lo : ℕ → Node
  hi : ℕ → Node
  bracket : ∀ p ∈ P, ∀ q ∈ Q,
    Bracket f z ξ K (lengthAt a z) (lo q) (restore f z (lengthAt a z) (word p q)) (hi q)
  lower : z ^ α ≤ R
  width : ∀ p ∈ P, R < (p : ℝ) ∧ (p : ℝ) ≤ R + ξ * R
  size : ∀ q ∈ Q, V ≤ q * scale z
  population : ξ * R / (16 * Real.log R) ≤ (P.card : ℝ)

namespace Window

variable {K : ℕ} {a z ξ α ε : ℝ} {f : ℕ → ℕ} {U : Box}
  (W : Window K a z ξ α f U)

def actual (p q : ℕ) : Node := restore f z (lengthAt a z) (W.word p q)
def node (j : TestIndex K) (q : ℕ) : Node := if j.1 then W.hi q else W.lo q
def spanAt (j : TestIndex K) (q : ℕ) : ℕ :=
  if j.1 then Frozen.upper (lengthAt a z) (W.hi q) else Frozen.lower (lengthAt a z) (W.lo q)
def familyAt (j : TestIndex K) (q : ℕ) := family f z j.2.val (W.node j q)
def marked (ε : ℝ) (j : TestIndex K) (S : Finset ℕ) (p q : ℕ) :=
  pinnedAt f z ε (W.actual p q) (W.node j q) (W.spanAt j q) j.2.val S

variable {p q : ℕ} {j : TestIndex K}

theorem actual_prod (hp : p ∈ W.P) (hq : q ∈ W.Q) : (W.actual p q).path.prod = p*q :=
  (restore_prod ..).trans (W.rect.prod p hp q hq)

theorem coprime (hp : p ∈ W.P) (hq : q ∈ W.Q) : p.Coprime q := by
  have hs : Squarefree (W.actual p q).path.prod := (W.bracket p hp q hq).middle.squarefree
  rw [W.actual_prod hp hq] at hs
  exact Nat.coprime_of_squarefree_mul hs

theorem observed (hz : LargeAt K z) (hq : q ∈ W.Q) (j : TestIndex K) :
    ∀ i ∈ small z ∪ (W.node j q).available, q.Coprime i := by
  obtain ⟨p,hp⟩ := W.rect.P_nonempty
  have hb := W.bracket p hp q hq
  intro i hi
  have hc : i.Coprime (W.actual p q).path.prod := by
    rcases mem_union.mp hi with h | h
    · exact small_coprime hb.middle hz h
    · apply available_coprime hb.middle
      unfold node at h
      split at h
      · rwa [hb.right_primes]
      · rwa [← hb.left_primes]
  rw [W.actual_prod hp hq] at hc
  exact (hc.of_dvd_right (dvd_mul_left _ _)).symm

theorem ready (hz : LargeAt K z) (hw : 8 ≤ w z) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (hK : 12 * (9 : ℝ) ^ a + 4 ≤ K) (hA : 0 < lengthAt a z) (hE : shift a z ≤ a)
    (hq : q ∈ W.Q) (j : TestIndex K) :
    Ready z K (W.spanAt j q) j.2.val (W.node j q).available (W.familyAt j q) := by
  obtain ⟨p,hp⟩ := W.rect.P_nonempty
  have hh := (W.bracket p hp q hq).both hz hw hξ hξ' hK hA hE j.2.val
  unfold familyAt node spanAt
  split <;> first | exact hh.1 | exact hh.2

theorem node_data (hz : LargeAt K z) (hq : q ∈ W.Q) (j : TestIndex K) :
    Included f z (lengthAt a z) (W.node j q) ∧ SieveTree.residual z (W.node j q) ≤ (K : ℝ) + 1 := by
  obtain ⟨p,hp⟩ := W.rect.P_nonempty
  have hb := W.bracket p hp q hq
  unfold node
  split
  · exact ⟨hb.right,hb.terminal⟩
  refine ⟨hb.left,le_trans ?_ hb.terminal⟩
  have hhi := Nat.cast_pos (α := ℝ) |>.mpr (hb.right.safe hz).prod_pos
  have hlo := Nat.cast_pos (α := ℝ) |>.mpr (hb.left.safe hz).prod_pos
  have hlt := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (lengthAt 2 z)) hhi
    (Nat.cast_le.mpr (hb.right_le.trans hb.left_le))
  exact add_le_add (div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos (Nat.cast_pos.mpr hz.ref_pos) hlo) hlt)
    (Real.log_pos hz.one_lt_w).le) le_rfl

theorem signal_mark (hz : LargeAt K z) (hp : p ∈ W.P) (hq : q ∈ W.Q)
    (h : Boxes.signal K a z ε ξ f (W.word p q)) :
    ∃ j : TestIndex K, ∃ S ∈ allPins z K, W.marked ε j S p q := by
  obtain ⟨m,hm,hm'⟩ := h _ _ (W.bracket p hp q hq)
  let i : Fin (K+2) := ⟨m,by omega⟩
  have hh (j : TestIndex K)
      (ha : markedAt f z ε (W.actual p q) (W.node j q) (W.spanAt j q) j.2.val) :
      ∃ S ∈ allPins z K, W.marked ε j S p q := by
    obtain ⟨S,hS,hh⟩ := ha
    have hs := NullModel.mem_pins.mpr hS
    have hn := W.node_data hz hq j
    exact ⟨S, mem_allPins hz hn.1 hn.2 hs,hs,hh⟩
  rcases hm' with hl | hr
  · exact ⟨(false,i), hh (false,i) hl⟩
  · exact ⟨(true,i), hh (true,i) hr⟩

theorem witness_of_short (hz : LargeAt K z) (hp : p ∈ W.P) (hq : q ∈ W.Q)
    {A : ℤ} {D : ℕ} {C : ℝ} (hR : 0 < W.R) (hD : 0 < D) (hr : Int.gcd A D = 1)
    (hal : aligns f A D p) (h : height W.R q f A D ≤ w z ^ C) :
    witness a z C f (A,D) (W.word p q) := by
  have hb := W.bracket p hp q hq
  have hpr : ∀ i ∈ W.word p q, i.Prime := by
    obtain ⟨F,_,hq',hc⟩ := W.rect.cell q hq
    have hmem := hc.admitted (mem_productWords.mpr ⟨p,hp,q,hq',rfl⟩)
    exact fun i hi =>
      (Nat.mem_primesLE.mp (mem_sdiff.mp ((History.mem_referencePrefixes.mp hmem).2.1 i hi)).1).2
  have hsize : p*q ≤ lengthAt a z := (W.actual_prod hp hq).symm.le.trans (bracket_prod hz hb)
  exact height_witness hz.one_lt_w (W.rect.prime p hp) (W.rect.squarefree q hq)
    (W.rect.prod p hp q hq) hpr hsize hR (W.width p hp).1.le hD hr hal h

end Window
end PrimeCover.LargeModulus
