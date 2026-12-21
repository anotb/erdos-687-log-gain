/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.FrozenBoxes
public import PrimeCover.FrozenBoxCut
public import Upstream.InteriorOpenAI
public import OAI.NumberTheory.Jacobsthal.Partitions.PaperGeometricRegularity
public import OAI.NumberTheory.Jacobsthal.Partitions.BinCutGapMovement

@[expose] public section

/-! # OpenAI regular words and full-box masses on P006 entries

OpenAI's reference root is used at parameter 1/100. For that root
paper_geometric_defect_mass applies to every subset of the reference
histories, including those coming from the P006 cut at any assignment.
The small-prime point sets and the cut itself still use lengthAt a z.
-/

noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosCorrectionLimit ErdosSourceReferenceMargin
open LogarithmicBinScale LogarithmicBinEndpoints LogarithmicBinLabels LogarithmicBinPartition
open LogarithmicBinMaps SourceStopPredicate RepresentativeAdmission
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Interior

variable {z ξ α C L D τ : ℝ} {K : ℕ} {ps : List ℕ}

def origin (z : ℝ) := sourceRootNode (1/100) z

theorem admitted_eq (z : ℝ) :
    admissible z = ReferenceAdmission.referencePrefixes (w z) (sourcePrimeSet (w z) z)
      (origin z).side (origin z).gap := by
  rw [admissible, History.prefixes_eq_O, root_gap_eq]
  rfl

theorem gap_eq (hz : LargeAt K z) (hp : ∀ p ∈ ps, p ∈ sourcePrimeSet (w z) z) :
    (PrimeHistories.terminal (w z) (origin z) ps).gap = wordGap z ps := by
  apply terminal_gap hz.ref_pos
  intro p h
  exact (Nat.mem_primesLE.mp (mem_sdiff.mp (hp p h)).1).2.pos

theorem gap_admitted (hz : LargeAt K z) (hp : ps ∈ admissible z) :
    (PrimeHistories.terminal (w z) (origin z) ps).gap = wordGap z ps :=
  gap_eq hz (History.mem_referencePrefixes.mp hp).2.1

theorem gap_node {f : ℕ → ℕ} {N : ℕ} {v : Node} (hz : LargeAt K z)
    (hv : Included f z N v) :
    (PrimeHistories.terminal (w z) (origin z) v.path.reverse).gap = residual z v := by
  rw [gap_admitted hz (hv.mem_prefixes hz), wordGap_path]

theorem source_power (hz : LargeAt K z) : (w z) ^ B z = z := by
  rw [B, Real.rpow_def_of_pos (zero_lt_one.trans hz.one_lt_w),
    mul_div_cancel₀ _ (Real.log_pos hz.one_lt_w).ne', Real.exp_log (zero_lt_one.trans hz.one_lt)]

theorem source_mass (F : Finset (List ℕ)) :
    (∑ ps ∈ F, ErdosPrimeInputs.PrimePrefixMass.prefixWeight ps) = wordMass F := rfl

theorem gap_movement (hz : LargeAt K z) (htop : w z < z) (hx : 0 < ξ)
    (hC : 0 ≤ C) (hcomp : Real.log (B z) ≤ 2 * Real.log (w z))
    (hsmall : 2 * C * ξ ≤ 1) {qs : List ℕ}
    (hp : ∀ p ∈ ps, p ∈ sourcePrimeSet (w z) z)
    (hq : ∀ p ∈ qs, p ∈ sourcePrimeSet (w z) z)
    (hplen : (ps.length : ℝ) ≤ C * Real.log (B z))
    (hqlen : (qs.length : ℝ) ≤ C * Real.log (B z))
    (he : ps.map (representative (w z) (LogarithmicBinEndpoints.lower (w z) z ξ)
      (width (w z) z ξ) (label (zero_lt_one.trans hz.one_lt_w) htop hx)) =
      qs.map (representative (w z) (LogarithmicBinEndpoints.lower (w z) z ξ)
      (width (w z) z ξ) (label (zero_lt_one.trans hz.one_lt_w) htop hx))) :
    |wordGap z ps - wordGap z qs| ≤ 1 := by
  have h₁ := source_prefix_movement hz.one_lt_w htop hx hC hcomp (origin z) ps hp hplen
  have h₂ := source_prefix_movement hz.one_lt_w htop hx hC hcomp (origin z) qs hq hqlen
  unfold representativeGap at h₁ h₂
  rw [gap_eq hz hp, he] at h₁
  rw [gap_eq hz hq] at h₂
  exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

open ErdosCofactorChoices ErdosSubsetWord FiniteBoxWordMass
open ActualWordSelection SafeSubsetBoxGeometry GeometricRegularWords GeometricBoxImages
open CanonicalSubsetBox

/-- These abbreviations retain all source data used in a full-box argument. -/
def regular (hz : LargeAt K z) (ht : w z < z) (hx : 0 < ξ) (C L α : ℝ) :=
  geometricWords hz.one_lt_w ht hx C (B z) (K : ℝ) L α (1/100) (origin z)

def indices (hz : LargeAt K z) (ht : w z < z) (hx : 0 < ξ) (C L α : ℝ) :=
  geometricBoxes hz.one_lt_w ht hx C (B z) (K : ℝ) L α (1/100) (origin z)

def full (z ξ : ℝ) := wordBox (globalBins (w z) z ξ)

theorem contains (hz : LargeAt K z) (ht : w z < z) (hx : 0 < ξ)
    (hp : ps ∈ regular hz ht hx C L α) :
    ∃ i ∈ indices hz ht hx C L α, ps ∈ full z ξ i := by
  have hd := ErdosPrimeInputs.PrimePrefixMass.mem_decreasingPrefixes.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  let lab := label (zero_lt_one.trans hz.one_lt_w) ht hx
  refine ⟨wordMultiplicity lab ps, Finset.mem_image.mpr ⟨ps, hp, rfl⟩,
    Finset.mem_image.mpr ⟨wordSelection lab ps, ?_, wordSelection_recovers lab ps hd.1⟩⟩
  exact wordSelection_mem hz.one_lt_w ht hx ps hd.2

theorem full_length (hz : LargeAt K z) (ht : w z < z) (hx : 0 < ξ)
    {i : Fin (binCount (w z) z ξ) → ℕ} (hp : ps ∈ full z ξ i) :
    ps.length = ∑ b, i b := by
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
  exact global_word_length hz.one_lt_w ht hx i g hg

theorem full_cover (hz : LargeAt K z) (ht : w z < z) (hx : 0 < ξ)
    (hC : 1 ≤ C) (hcomp : Real.log (B z) ≤ 2 * Real.log (w z))
    (hlog : 1 ≤ Real.log (w z)) (hsmall : 2 * C * ξ ≤ 1)
    (hdef : ∀ F ⊆ admissible z, (∀ ps ∈ F, wordGap z ps ≤ K) →
      B z ^ 2 * wordMass (F \ regular hz ht hx C L α) ≤ τ)
    (htotal : ∀ M : Finset (Fin (binCount (w z) z ξ) → ℕ),
      (∀ i ∈ M, SafeAnchor hz.one_lt_w ht hx C (B z) (K : ℝ) (origin z) i) →
      B z ^ 2 * (∑ i ∈ M, selectionMass (globalBins (w z) z ξ) i) ≤ D) :
    Cover z K τ D (regular hz ht hx C L α) (indices hz ht hx C L α) (full z ξ) := by
  have hc := zero_le_one.trans hC
  have hm : 2 * (ξ / Real.log (w z)) ≤ 6 * (2 * C * ξ) := by
    have h₁ := div_le_self hx.le hlog
    nlinarith
  have ha : ∀ i ∈ indices hz ht hx C L α,
      SafeAnchor hz.one_lt_w ht hx C (B z) (K : ℝ) (origin z) i :=
    geometric_box_anchor hz.one_lt_w ht hx hc hcomp hm (origin z)
  have hd : Pairwise (fun i j => Disjoint (globalBins (w z) z ξ i) (globalBins (w z) z ξ j)) :=
    fun i j hij => bins_pairwise_disjoint (zero_lt_one.trans hz.one_lt_w) ht hx i j hij
  refine ⟨hdef, ?_, fun _ hp => contains hz ht hx hp, ?_, ?_, ?_, ?_⟩
  · have he (i : Fin (binCount (w z) z ξ) → ℕ) :
        wordMass (full z ξ i) = selectionMass (globalBins (w z) z ξ) i :=
      wordBox_mass _ i hd
    simp only [he]
    exact htotal _ ha
  · exact fun i _ j _ hij => wordBoxes_disjoint _ hd i j hij
  · intro i hi qs hq
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
    rw [admitted_eq]
    exact (anchored_choice_geometry hz.one_lt_w ht hx hc hcomp (origin z) i (ha i hi) g hg).1
  · intro i _ ps hp qs hq
    exact (full_length hz ht hx hp).trans (full_length hz ht hx hq).symm
  · intro i hi ps hp qs hq
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨b, hb, hlen, _⟩ := ha i hi
    rw [global_word_length hz.one_lt_w ht hx i b hb] at hlen
    exact gap_movement hz ht hx hc hcomp hsmall
      (word_source_membership hz.one_lt_w ht hx i g hg)
      (word_source_membership hz.one_lt_w ht hx i k hk)
      (by rw [global_word_length hz.one_lt_w ht hx i g hg]; exact hlen)
      (by rw [global_word_length hz.one_lt_w ht hx i k hk]; exact hlen)
      (selection_representatives_eq hz.one_lt_w ht hx i g k hg hk)

/-- D is uniform in the defect budget and the bin width. The alphabet,
regular set and full boxes have no dependence on the true count length. -/
theorem eventual_cover (hK : 3 ≤ (K : ℝ)) (hL : 0 ≤ L) :
    ∃ D : ℝ, 0 < D ∧ ∀ τ : ℝ, 0 < τ →
      ∃ C α η : ℝ, 1 ≤ C ∧ 0 < α ∧ α ≤ 1/400 ∧ 0 < η ∧
      ∀ ξ : ℝ, ∀ hx : 0 < ξ, ξ ≤ η → ∀ᶠ z : ℝ in atTop,
      ∃ hz : LargeAt K z, ∃ ht : w z < z,
        (w z) ^ ((1/4 : ℝ)) ≤ α * B z ∧
        Cover z K τ D (regular hz ht hx C L α) (indices hz ht hx C L α) (full z ξ) := by
  obtain ⟨D, B₀, W, hD, _, _, htotal⟩ := ActualSafeBoxMass.uniform_safe_box_mass K hK
  obtain ⟨C, E, hC, hE, hgeom⟩ :=
    PaperGeometricRegularity.paper_geometric_defect_mass K hK L hL
  refine ⟨D, hD, ?_⟩
  intro τ hτ
  have hc := zero_lt_one.trans_le hC
  obtain ⟨α, hα, hα', htest⟩ := hgeom C le_rfl (τ/2) (half_pos hτ)
  refine ⟨C, α, min 1 (min (1 / (20 * C)) ((τ/2) / (2 * E * C))),
    hC, hα, hα', by positivity, ?_⟩
  intro ξ hx hξ
  obtain ⟨h₁, h₂, h₃⟩ := (show ξ ≤ 1 ∧ ξ ≤ 1 / (20 * C) ∧ ξ ≤ τ / 2 / (2 * E * C) by
    simpa only [le_min_iff] using hξ)
  have hsmall : 20 * C * ξ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h₂
  have hsmall' : 2 * C * ξ ≤ 1 := by linarith
  have hbudget : E * (2 * C * ξ) + τ / 2 ≤ τ := by
    linarith [(le_div_iff₀ (show 0 < 2 * E * C by positivity)).mp h₃]
  filter_upwards [htest ξ hx h₁ hsmall, actual_root_eventually (1/100),
    eventually_LargeAt K, rootB_tendsto.eventually (eventually_ge_atTop B₀),
    tendsto_w_atTop.eventually (eventually_ge_atTop W),
    (Real.tendsto_log_atTop.comp tendsto_w_atTop).eventually (eventually_ge_atTop 1)]
    with z htestZ hroot hz hb hw hlog
  obtain ⟨_, _, hcomp, hlo, hhi, _, hcons⟩ := hroot
  obtain ⟨_, ht, hsearch, hdef⟩ := htestZ
  refine ⟨hz, ht, hsearch, full_cover hz ht hx hC hcomp hlog hsmall' ?_ ?_⟩
  · intro F hF hg
    have hp := hF
    rw [admitted_eq] at hp
    have hgap : ∀ ps ∈ F, (PrimeHistories.terminal (w z) (origin z) ps).gap ≤ K :=
      fun ps hps => (gap_admitted hz (hF hps)).trans_le (hg ps hps)
    exact (hdef (origin z) rfl hlo hhi hcons rfl rfl F hp hgap).trans hbudget
  · exact htotal (B z) (w z) z hb hw hz.one_lt_w ht ξ C hx hc.le hcomp hsmall'
      (origin z) rfl hlo hhi hcons rfl rfl (source_power hz)

/-- This is a statement about the specific OpenAI bins and choices. It
contains no assumption about irregular mass, total mass, interval rounding,
the harmonic main term or detection of endpoint failures. -/
def Arithmetic : Prop :=
  ∀ a : ℝ, 2 ≤ a → ∀ᶠ K : ℕ in atTop, ∀ δ θ σ : ℝ, 0 < δ → 0 < θ → 0 < σ →
    ∀ C α : ℝ, 1 ≤ C → 0 < α → α ≤ 1 / 400 →
    ∃ η : ℝ, 0 < η ∧ ∀ ξ : ℝ, ∀ hx : 0 < ξ, ξ ≤ η → ∀ᶠ z : ℝ in atTop,
      ∀ hz : LargeAt K z, ∀ ht : w z < z, (w z) ^ ((1/4 : ℝ)) ≤ α * B z →
      let G := regular hz ht hx C (2 * ((K : ℝ) + 11) + 5) α
      let M := indices hz ht hx C (2 * ((K : ℝ) + 11) + 5) α
      (∃ τ D, Cover z K τ D G M (full z ξ)) →
      ∀ f : ℕ → ℕ, Nonempty (Remaining K a z δ ξ θ σ f (active z K G M (full z ξ)))

theorem bounds (h : Arithmetic) : Boxes.Bounds := by
  intro a ha
  filter_upwards [h a ha, eventually_ge_atTop 3] with K hK hk
  intro δ τ hδ hτ
  have hk' : 3 ≤ (K : ℝ) := by exact_mod_cast hk
  obtain ⟨D, hD, hgeom⟩ :=
    eventual_cover hk' (show 0 ≤ 2 * ((K : ℝ) + 11) + 5 by positivity)
  obtain ⟨C, α, η, hC, hα, hα', hη, hcover⟩ := hgeom (τ / 3) (by positivity)
  obtain ⟨η', hη', hc⟩ := hK δ (τ / (3 * D)) (τ / 3) hδ
    (by positivity) (by positivity) C α hC hα hα'
  let ξ := min δ (min η η')
  have hx : 0 < ξ := lt_min hδ (lt_min hη hη')
  have h₁ : ξ ≤ η := (min_le_right ..).trans (min_le_left ..)
  have h₂ : ξ ≤ η' := (min_le_right ..).trans (min_le_right ..)
  refine ⟨ξ, hx, min_le_left .., ?_⟩
  filter_upwards [hcover ξ hx h₁, hc ξ hx h₂] with z hdata hcapt
  obtain ⟨hz, ht, hsearch, hgeom⟩ := hdata
  intro f
  obtain ⟨r⟩ := hcapt hz ht hsearch ⟨_, _, hgeom⟩ f
  exact ⟨hgeom.toData hz hD r⟩

theorem control (h : Arithmetic) : Control :=
  Boxes.frozen_of_bounds (bounds h)

theorem cut_estimates (h : Arithmetic) {c : ℝ} (hc : 0 < c) : CutEstimates c :=
  cuts_of_frozen input_sieve input_tail (control h) hc

end PrimeCover.SieveTree.Frozen.Source
