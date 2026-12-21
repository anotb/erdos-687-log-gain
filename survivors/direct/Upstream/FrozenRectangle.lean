/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.FrozenCells
public import OAI.NumberTheory.Jacobsthal.Partitions.SourceLabelCount
public import OAI.NumberTheory.Jacobsthal.Paths.FiniteBoxWordMass

@[expose] public section

/-! # Isolated-prime rectangles and the P006 refinement of OpenAI cells -/

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosCofactorChoices ErdosSubsetWord SingletonBinSelection FiniteBoxWordMass
open ErdosInverseCells ErdosGeometricValueCells ErdosInverseBoxHeight
open LogarithmicBinScale LogarithmicBinPartition LogarithmicBinEndpoints
open ErdosInversePrimeBin
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Boxes

variable {n K k M₀ p q : ℕ} {P : Fin n → Finset ℕ} {m : Fin n → ℕ} {i : Fin n}
  {f : ℕ → ℕ} {z ξ Q : ℝ}

def pairWord (p q : ℕ) : List ℕ := (p * q).primeFactors.sort (· ≥ ·)

theorem fill_prod (b : Fin n → Finset ℕ) (i : Fin n) (p : ℕ) (he : b i = ∅) :
    selectionProduct (fillSelection b i p) = p * selectionProduct b := by
  unfold selectionProduct
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
    (fun j => ∏ l ∈ b j, l) (mem_univ i)]
  simp only [fillSelection, Function.update_self, prod_singleton, he, prod_empty, one_mul]
  congr 1
  exact prod_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])

theorem fill_word (hP : ∀ j, ∀ r ∈ P j, r.Prime)
    (hd : Pairwise (fun j l => Disjoint (P j) (P l))) (hm : m i = 1)
    (hp : p ∈ P i) {b : Fin n → Finset ℕ} (hb : b ∈ selections P (eraseMultiplicity m i)) :
    descendingWord (fillSelection b i p) = pairWord p (selectionProduct b) := by
  have hh := fill_selection_mem P m i hm b hb p hp
  have hf := (mem_selections _ _ _).mp hh
  rw [pairWord, ← fill_prod b i p (erased_coordinate_empty P m i b hb),
    selectionProduct_primeFactors P hP hd _ (fun j => (hf j).1)]
  rfl

theorem pair_data (hP : ∀ j, ∀ r ∈ P j, r.Prime)
    (hd : Pairwise (fun j l => Disjoint (P j) (P l))) (hm : m i = 1)
    (hp : p ∈ P i) (hq : q ∈ cofactorChoices P (eraseMultiplicity m i)) :
    pairWord p q ∈ wordBox P m ∧ (pairWord p q).prod = p * q := by
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
  have hh := fill_selection_mem P m i hm b hb p hp
  have hf := (mem_selections _ _ _).mp hh
  rw [← fill_word hP hd hm hp hb]
  exact ⟨mem_image.mpr ⟨_, hh, rfl⟩, (descendingWord_product P hd _
    (fun j => (hf j).1)).trans (fill_prod b i p (erased_coordinate_empty P m i b hb))⟩

theorem box_product (hP : ∀ j, ∀ r ∈ P j, r.Prime)
    (hd : Pairwise (fun j l => Disjoint (P j) (P l))) (hm : m i = 1) :
    wordBox P m = productWords (P i) (cofactorChoices P (eraseMultiplicity m i)) pairWord := by
  ext ps
  rw [mem_productWords]
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := mem_image.mp h
    obtain ⟨p, hp, _, he⟩ := singleton_selection_recovery P m i hm b hb
    have ha := erase_selection_mem P m b hb i
    refine ⟨p, hp, _, mem_image.mpr ⟨_, ha, rfl⟩, ?_⟩
    rw [← fill_word hP hd hm hp ha, he]
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact (pair_data hP hd hm hp hq).1

theorem pair_inj (hP : ∀ j, ∀ r ∈ P j, r.Prime)
    (hd : Pairwise (fun j l => Disjoint (P j) (P l))) (hm : m i = 1) :
    Set.InjOn (fun pq : ℕ × ℕ => pairWord pq.1 pq.2)
      (↑(P i ×ˢ cofactorChoices P (eraseMultiplicity m i)) : Set (ℕ × ℕ)) := by
  rintro ⟨p, q⟩ h₁ ⟨r, s⟩ h₂ he
  obtain ⟨hp, hq⟩ := mem_product.mp h₁
  obtain ⟨hr, hs⟩ := mem_product.mp h₂
  change pairWord p q = pairWord r s at he
  have heq := congrArg List.prod he
  rw [(pair_data hP hd hm hp hq).2, (pair_data hP hd hm hr hs).2] at heq
  have hpr : p = r := by
    obtain ⟨b, hb, hbe⟩ := mem_image.mp hq
    obtain ⟨c, hc, hce⟩ := mem_image.mp hs
    have hf := fill_selection_mem P m i hm b hb p hp
    have hg := fill_selection_mem P m i hm c hc r hr
    have hprod : selectionProduct (fillSelection b i p) = selectionProduct (fillSelection c i r) := by
      rw [fill_prod b i p (erased_coordinate_empty P m i b hb),
        fill_prod c i r (erased_coordinate_empty P m i c hc), hbe, hce, heq]
    have hbc := congrFun (selectionProduct_injOn P m hP hd hf hg hprod) i
    simpa [fillSelection] using hbc
  subst r
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (hP i p hp).pos heq)

theorem box_volume (hP : ∀ j, ∀ r ∈ P j, r.Prime)
    (hd : Pairwise (fun j l => Disjoint (P j) (P l))) (hm : m i = 1) :
    volume (wordBox P m) =
      (∑ p ∈ P i, 1 / (p : ℝ)) *
      ∑ q ∈ cofactorChoices P (eraseMultiplicity m i), 1 / (q : ℝ) := by
  rw [box_product hP hd hm, volume, productWords, sum_image (pair_inj hP hd hm),
    sum_product, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [weight, (pair_data hP hd hm hp hq).2, Nat.cast_mul, one_div, mul_inv,
    one_div, one_div]

theorem cofactorHit_eq_rep (f : ℕ → ℕ) (hq : Squarefree q) :
    cofactorHit q f = rep f q := by
  obtain ⟨hl, hu, hh⟩ := cofactorHit_spec q hq f
  exact Represents.unique ⟨hl, hu, hh⟩ hq

/-- The extra piece of information in P006 is the least prime of q. -/
abbrev CellLabel (k M₀ r : ℕ) := InitialLabel k M₀ × Fin (r + 1)

def cellLabel (f : ℕ → ℕ) (Q ξ : ℝ) (k M₀ r q : ℕ) : CellLabel k M₀ r :=
  (initialLabel f Q ξ k M₀ q, ⟨min q.minFac r, Nat.lt_succ_of_le (min_le_right ..)⟩)

theorem cellLabel_card (k M₀ r : ℕ) [NeZero M₀] :
    Fintype.card (CellLabel k M₀ r) = (k + 1) * M₀ ^ 2 * (r + 1) := by
  change Fintype.card (InitialLabel k M₀ × Fin (r + 1)) = _
  rw [Fintype.card_prod, Fintype.card_fin, initialLabel_card]

theorem same_cell {r s : ℕ} (hQ : 0 < Q) (hx : 0 < ξ)
    (hq : Squarefree q) (hs : Squarefree s)
    (hvalq : Q / (1 + ξ) ^ k ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q)
    (hvals : Q / (1 + ξ) ^ k ≤ (s : ℝ) ∧ (s : ℝ) ≤ Q)
    (hlq : q.minFac ≤ r) (hls : s.minFac ≤ r)
    (he : cellLabel f Q ξ k M₀ r q = cellLabel f Q ξ k M₀ r s) :
    (q : ℝ) ≤ (1 + ξ) * s ∧ q.minFac = s.minFac ∧
      q ≡ s [MOD M₀] ∧ rep f q ≡ rep f s [MOD M₀] := by
  obtain ⟨h₁, h₂, h₃⟩ := same_initial_label f Q ξ k M₀ q s (congrArg Prod.fst he)
  have hpos : 0 < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
  rw [cofactorHit_eq_rep f hq, cofactorHit_eq_rep f hs] at h₃
  refine ⟨(div_le_iff₀ hpos).mp
    (same_index_ratio hQ hx hvalq.1 hvalq.2 hvals.1 hvals.2 h₁), ?_,
    Int.natCast_modEq_iff.mp h₂, Int.natCast_modEq_iff.mp h₃⟩
  simpa only [cellLabel, min_eq_left hlq, min_eq_left hls] using
    congrArg (fun b : CellLabel k M₀ r => b.2.val) he

open ErdosInverseEuler

local instance small_neZero (x : ℝ) : NeZero (smallModulus x) :=
  ⟨(smallModulus_pos x).ne'⟩

/-- The extra coordinate for the least prime costs only a fixed power
of w, uniformly over all grid lengths in the permitted range. -/
theorem cellLabel_count (C ε : ℝ) (K : ℕ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ k : ℕ, (k : ℝ) ≤ C * Real.log (B z) →
      (Fintype.card (CellLabel k (smallModulus (w z)) ⌊w z ^ (K + 1)⌋₊) : ℝ) ≤
        sourceZ z ^ ε := by
  filter_upwards [source_initial_label_count C (ε/2) hC (half_pos hε),
    log_pow_le_sourceZ (K+2) (ε/2) (half_pos hε),
    tendsto_w_atTop.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1)]
    with z h₁ h₂ hw hlog
  intro k hk
  have hw₀ : 0 < w z := by linarith
  have hwl : w z ≤ Real.log z := by
    have hp : 0 ≤ Real.log z := by
      by_contra! hn
      have hneg : w z ≤ 0 := div_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg _)
      linarith
    exact div_le_self hp (one_le_pow₀ (show 1 ≤ Real.log (Real.log z) from hlog))
  have hlt : ((⌊w z ^ (K + 1)⌋₊ + 1 : ℕ) : ℝ) ≤ sourceZ z ^ (ε / 2) := by
    rw [Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ ((pow_le_pow_left₀ hw₀.le hwl (K + 2)).trans h₂)
    have hp : 1 ≤ w z ^ (K + 1) := one_le_pow₀ (by linarith)
    rw [pow_succ (w z) (K + 1)]
    nlinarith [Nat.floor_le (pow_nonneg hw₀.le (K + 1))]
  rw [cellLabel_card, Nat.cast_mul]
  refine (mul_le_mul (h₁ k hk) hlt (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.exp_pos _).le _)).trans_eq ?_
  rw [← Real.rpow_add (show 0 < sourceZ z from Real.exp_pos _), add_halves]

/-- Label the cofactor alone, keeping the whole isolated prime bin. -/
def grid (f : ℕ → ℕ) (z ξ : ℝ) (K : ℕ) (m : Fin (binCount (w z) z ξ) → ℕ) :=
  cellLabel f (cofactorScale z ξ m) ξ (∑ j, m j) (smallModulus (w z)) ⌊w z ^ (K + 1)⌋₊

variable {ι : Type*} {τ D : ℝ} {G : Box} {I : Finset ι} {box : ι → Box}

/-- The full rectangle property for an actual P006 cell, including the
cofactor congruences used by the modular-lines argument. -/
theorem rectangular_cell (h : Cover z K τ D G I box) (hz : LargeAt K z)
    (ht : w z < z) (hx : 0 < ξ)
    (b : Fin (binCount (w z) z ξ) → ℕ) (j : Fin (binCount (w z) z ξ))
    (hu : wordBox (globalBins (w z) z ξ) b ∈ active z K G I box)
    (hb : b j = 1)
    (hbig : w z ^ (K + 1) ≤ LogarithmicBinEndpoints.lower (w z) z ξ j)
    (hn : (globalBins (w z) z ξ j).Nonempty)
    {S : Finset ℕ} (hS : S ⊆ cofactorChoices (globalBins (w z) z ξ) (eraseMultiplicity b j))
    (hs : S.Nonempty)
    (hgrid : ∀ q ∈ S, ∀ r ∈ S,
      grid f z ξ K (eraseMultiplicity b j) q = grid f z ξ K (eraseMultiplicity b j) r) :
    Cell z ξ K (productWords (globalBins (w z) z ξ j) S pairWord) ∧
    ∀ q ∈ S, ∀ r ∈ S, q ≡ r [MOD smallModulus (w z)] ∧
      rep f q ≡ rep f r [MOD smallModulus (w z)] := by
  let P := globalBins (w z) z ξ
  let d := eraseMultiplicity b j
  have hw := zero_lt_one.trans hz.one_lt_w
  have hP : ∀ i, ∀ p ∈ P i, p.Prime := fun i _ hp => (bin_prime_in_source hw ht hx i hp).1
  have hd : Pairwise (fun i j => Disjoint (P i) (P j)) :=
    fun i j hij => bins_pairwise_disjoint hw ht hx i j hij
  have hp : ∀ p ∈ P j, p.Prime ∧ w z ^ (K + 1) < (p : ℝ) := by
    intro p h₁
    have h₂ := (mem_primeBin (endpoint_pos hw j.1).le (effectiveWidth_pos hw ht hx).le p).mp h₁
    exact ⟨h₂.1, hbig.trans_lt h₂.2.1⟩
  have hpw : ∀ p ∈ P j, ∀ s ∈ P j, (p : ℝ) ≤ (1 + ξ) * s := by
    intro p h₁ s h₂
    have ha := (mem_primeBin (endpoint_pos hw j.1).le (effectiveWidth_pos hw ht hx).le p).mp h₁
    have hc := (mem_primeBin (endpoint_pos hw j.1).le (effectiveWidth_pos hw ht hx).le s).mp h₂
    exact ha.2.2.trans (mul_le_mul (add_le_add_right (effectiveWidth_le hw ht hx) _)
      hc.2.1.le (endpoint_pos hw j.1).le (by positivity))
  have hword := fun p (h₁ : p ∈ P j) q (h₂ : q ∈ S) => pair_data hP hd hb h₁ (hS h₂)
  have hl : ∀ q ∈ S, q.minFac ≤ ⌊w z ^ (K + 1)⌋₊ := by
    intro q hq
    obtain ⟨p, h₁⟩ := hn
    obtain ⟨ha, _, hg⟩ := h.active_range hu
    obtain ⟨h₃, h₄⟩ := hword p h₁ q hq
    exact Nat.le_floor (cofactor_last hz (ha h₃) (hg _ h₃).2 (hp _ h₁).1 (hp _ h₁).2 h₄).2
  have hdata := fun q (hq : q ∈ S) r (hr : r ∈ S) =>
    same_cell (actual_cofactorScale_pos hw ht hx d) hx
      (actual_cofactor_squarefree hw ht hx d q (hS hq))
      (actual_cofactor_squarefree hw ht hx d r (hS hr))
      (actual_cofactor_range hw ht hx d q (hS hq))
      (actual_cofactor_range hw ht hx d r (hS hr))
      (hl _ hq) (hl _ hr) (hgrid q hq r hr)
  exact ⟨h.product_cell hz hx.le hu hn hs hword hp hpw
    (fun q hq r hr => (hdata q hq r hr).1)
    (fun q hq r hr => (hdata q hq r hr).2.1),
    fun q hq r hr => (hdata q hq r hr).2.2⟩

end PrimeCover.SieveTree.Frozen.Source
