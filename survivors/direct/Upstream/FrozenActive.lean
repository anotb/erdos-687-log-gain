/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.FrozenBoxes
public import Upstream.FrozenRectangle

@[expose] public section

/-! # Rectangles for all active source boxes -/

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosCofactorChoices ErdosSubsetWord SingletonBinSelection FiniteBoxWordMass
open ErdosInverseCells ErdosInverseBoxHeight ErdosInverseEuler
open LogarithmicBinScale LogarithmicBinPartition LogarithmicBinEndpoints LogarithmicBinLabels
open IsolatedBinGeometry IsolatedRealPrimeRange GeometricRegularWords
open ActualWordSelection ActualRegularBoxes GeometricBoxImages
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Boxes

variable {K : ℕ} {α C L z ξ τ D : ℝ} {U : Box}

/-- Find a singleton prime bin which cannot contain the last prime.
The multiplicities refer to the full box before removing that bin. -/
theorem active_isolated (hz : LargeAt K z) (ht : w z < z) (hx : 0 < ξ)
    (hK : (K : ℝ) + 1 ≤ (w z) ^ ((1/4 : ℝ))) (hscale : (w z) ^ ((1/4 : ℝ)) ≤ α * B z)
    (hu : U ∈ active z K (regular hz ht hx C L α) (indices hz ht hx C L α) (full z ξ)) :
    ∃ m ∈ indices hz ht hx C L α, ∃ i : Fin (binCount (w z) z ξ),
      U = full z ξ m ∧ m i = 1 ∧ ((∑ b, m b : ℕ) : ℝ) ≤ C * Real.log (B z) ∧
      (globalBins (w z) z ξ i).Nonempty ∧
      w z ^ (K + 1) ≤ LogarithmicBinEndpoints.lower (w z) z ξ i ∧
      z ^ α ≤ LogarithmicBinEndpoints.lower (w z) z ξ i ∧
      LogarithmicBinEndpoints.upper (w z) z ξ i ≤ z ^ ((1/100 : ℝ)) := by
  obtain ⟨⟨m, hm, he⟩, _⟩ := mem_active hu
  refine ⟨m, hm, ?_⟩
  obtain ⟨ps, hps, hmp⟩ := mem_image.mp hm
  obtain ⟨p, hp, hb⟩ := geometric_isolated_prime hz.one_lt_w ht hx (origin z) ps hps
  have hw := zero_lt_one.trans hz.one_lt_w
  let lab := label hw ht hx
  let i := lab p
  have hd := ErdosPrimeInputs.PrimePrefixMass.mem_decreasingPrefixes.mp
    (mem_filter.mp (mem_filter.mp hps).1).1
  have hsel : wordSelection lab ps ∈ selections (globalBins (w z) z ξ) m := by
    rw [← hmp]
    exact wordSelection_mem hz.one_lt_w ht hx ps hd.2
  have hi : p ∈ wordSelection lab ps i := mem_filter.mpr ⟨List.mem_toFinset.mpr hp, rfl⟩
  have hs := (mem_selections _ _ _).mp hsel i
  have hpos : 0 < m i := hs.2 ▸ card_pos.mpr ⟨p, hi⟩
  have hocc : i ∈ occupiedSearch (w z) z ξ m :=
    mem_filter.mpr ⟨mem_univ i, isolated_bin_search hb hscale, hpos⟩
  have hone := regular_boxes_search_singletons hz.one_lt_w ht hx (origin z) m
    (geometric_boxes_subset hz.one_lt_w ht hx (origin z) hm) i hocc
  refine ⟨i, he.symm, hone, ?_, ⟨p, hs.1 hi⟩, ?_,
    isolated_real_range hz.one_lt_w ht hx (source_power hz) hb⟩
  · rw [← global_word_length hz.one_lt_w ht hx m _ hsel, wordSelection_recovers _ ps hd.1]
    exact (mem_filter.mp (mem_filter.mp hps).1).2.1
  · have hle := hK.trans (hscale.trans hb.1)
    apply (Real.log_le_log_iff (pow_pos hw _) (endpoint_pos hw i.1)).mp
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact (le_div_iff₀ (Real.log_pos hz.one_lt_w)).mp hle

/-- A single refined label chooses a cofactor cell. The complete isolated
bin is retained, including primes which will not subsequently be marked. -/
theorem active_rectangle (hz : LargeAt K z) (ht : w z < z) (hx : 0 < ξ)
    (hK : (K : ℝ) + 1 ≤ (w z) ^ ((1/4 : ℝ))) (hscale : (w z) ^ ((1/4 : ℝ)) ≤ α * B z)
    (h : Cover z K τ D (regular hz ht hx C L α) (indices hz ht hx C L α) (full z ξ))
    (hu : U ∈ active z K (regular hz ht hx C L α) (indices hz ht hx C L α) (full z ξ)) :
    ∃ P Q : Finset ℕ, Rectangle z ξ K U P Q pairWord ∧
      (∀ p ∈ P, z ^ α < (p : ℝ) ∧ (p : ℝ) ≤ z ^ ((1/100 : ℝ))) := by
  obtain ⟨m, _, i, rfl, hone, _, hn, hbig, hlo, hhi⟩ := active_isolated hz ht hx hK hscale hu
  let P := globalBins (w z) z ξ
  let d := eraseMultiplicity m i
  let Q := cofactorChoices P d
  have hw := zero_lt_one.trans hz.one_lt_w
  have hP : ∀ j, ∀ p ∈ P j, p.Prime := fun j _ hp => (bin_prime_in_source hw ht hx j hp).1
  have hd : Pairwise (fun i j => Disjoint (P i) (P j)) :=
    fun i j hij => bins_pairwise_disjoint hw ht hx i j hij
  have he : full z ξ m = productWords (P i) Q pairWord := box_product hP hd hone
  have hQ : Q.Nonempty := by
    obtain ⟨_, ps, hp, _⟩ := mem_active hu
    rw [he] at hp
    obtain ⟨_, _, q, hq, _⟩ := mem_productWords.mp hp
    exact ⟨q, hq⟩
  refine ⟨P i, Q, ⟨hn, hQ, he, fun p hp q hq => (pair_data hP hd hone hp hq).2,
    pair_inj hP hd hone, hP i, fun q hq => actual_cofactor_squarefree hw ht hx d q hq,
    ?_⟩, ?_⟩
  · intro q hq
    let tag := grid (fun _ => 0) z ξ K d
    let F := Q.filter fun r => tag r = tag q
    have hsub : F ⊆ Q := filter_subset _ _
    have hqF : q ∈ F := mem_filter.mpr ⟨hq, rfl⟩
    refine ⟨F, hsub, hqF, ?_⟩
    exact (rectangular_cell (f := fun _ => 0) h hz ht hx m i hu hone hbig hn hsub
      ⟨q, hqF⟩ (fun _ hr _ hs => (mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm)).1
  · intro p hp
    have hh := (ErdosInversePrimeBin.mem_primeBin (endpoint_pos hw i.1).le
      (effectiveWidth_pos hw ht hx).le p).mp hp
    exact ⟨hlo.trans_lt hh.2.1, hh.2.2.trans hhi⟩

end PrimeCover.SieveTree.Frozen.Source
