/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.FrozenWords

@[expose] public section

/-! # Charging defects and full boxes at the actual cut

The geometric input is independent of the assignment and of the stop.
The two remaining inputs concern hard words without a stop and
the exceptional fraction of each full box, respectively.
-/

noncomputable section
namespace PrimeCover.SieveTree.Frozen
open Finset Filter Interior
open scoped Classical

variable {ι : Type*} {f : ℕ → ℕ} {e : Node → Bool} {K : ℕ} {a z ξ δ τ C θ σ : ℝ}
  {F G H : Finset (List ℕ)} {M : Finset ι} {box : ι → Finset (List ℕ)}

def wordMass (F : Finset (List ℕ)) : ℝ := ∑ ps ∈ F, History.prefixWeight ps

theorem wordMass_mono (h : F ⊆ G) : wordMass F ≤ wordMass G := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro ps _ _
  rw [weight_eq]
  positivity

/-- Words of entries still reached and having no successful pair of
endpoints. This is a subset of the original, uncut history space. -/
def failures (a z δ ξ : ℝ) (K : ℕ) (f : ℕ → ℕ) (e : Node → Bool) : Finset (List ℕ) :=
  ((entries K a z f e).filter (miss f a z δ ξ K)).image fun v => v.path.reverse

theorem mem_failures {ps : List ℕ} (h : ps ∈ failures a z δ ξ K f e) (hz : LargeAt K z) :
    ps ∈ admissible z ∧ (K : ℝ)/3 < wordGap z ps ∧ wordGap z ps ≤ K ∧
    miss f a z δ ξ K (restore f z (lengthAt a z) ps) := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp h
  obtain ⟨hi, hm⟩ := mem_filter.mp hv
  have he := is_entry hz hi
  rw [wordGap_path, restore, he.included.recover]
  exact ⟨he.included.mem_prefixes hz, (he.range hz).1, (he.range hz).2, hm⟩

theorem failure_mass (hz : LargeAt K z) :
    wordMass (failures a z δ ξ K f e) =
    reciprocalMass ((entries K a z f e).filter (miss f a z δ ξ K)) := by
  unfold wordMass failures
  rw [sum_image (paths_injective (fun _ hv => (is_entry hz (mem_filter.mp hv).1).included))]
  simp only [weight_eq, List.prod_reverse]
  rfl

/-- Independent reference geometry. The index i fixes all bin
multiplicities, and box i contains the entire family of choices. -/
structure Cover (z : ℝ) (K : ℕ) (τ C : ℝ) (G : Finset (List ℕ))
    (M : Finset ι) (box : ι → Finset (List ℕ)) : Prop where
  defect : ∀ F ⊆ admissible z, (∀ ps ∈ F, wordGap z ps ≤ K) →
    B z ^ 2 * wordMass (F \ G) ≤ τ
  total : B z ^ 2 * (∑ i ∈ M, wordMass (box i)) ≤ C
  covered : ∀ ps ∈ G, ∃ i ∈ M, ps ∈ box i
  disjoint : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (box i) (box j)
  admitted : ∀ i ∈ M, box i ⊆ admissible z
  length : ∀ i ∈ M, ∀ ps ∈ box i, ∀ qs ∈ box i, ps.length = qs.length
  movement : ∀ i ∈ M, ∀ ps ∈ box i, ∀ qs ∈ box i, |wordGap z ps - wordGap z qs| ≤ 1

/-- A full box meeting a failed entry has the required range on all
its words, irrespective of whether those words are first passages. -/
theorem Cover.range (h : Cover z K τ C G M box) (hz : LargeAt K z) {i : ι} (hi : i ∈ M)
    {ps : List ℕ} (hps : ps ∈ box i) (hf : ps ∈ failures a z δ ξ K f e) :
    ∀ qs ∈ box i, (K : ℝ) / 3 - 1 ≤ wordGap z qs ∧ wordGap z qs ≤ (K : ℝ) + 1 := by
  intro qs hqs
  obtain ⟨_, h₁, h₂, _⟩ := mem_failures hf hz
  obtain ⟨h₃, h₄⟩ := abs_le.mp (h.movement i hi ps hps qs hqs)
  constructor <;> linarith

/-- A cell inherits admission, common length and the entry range from
its full box. The geometry of the cell supplies its common least prime
and the width bound on products. -/
theorem Cover.cell (h : Cover z K τ C G M box) (hz : LargeAt K z) {i : ι} (hi : i ∈ M)
    {ps : List ℕ} (hps : ps ∈ box i) (hf : ps ∈ failures a z δ ξ K f e)
    (hF : F ⊆ box i) (hn : F.Nonempty) (hc : ∃ p, ∀ ps ∈ F, ∃ pre, ps = pre ++ [p])
    (hw : ∀ ps ∈ F, ∀ qs ∈ F, (ps.prod : ℝ) ≤ (1 + ξ) ^ 2 * qs.prod) :
    Cell z ξ K F :=
  ⟨hn, hF.trans (h.admitted i hi), hc,
    fun _ hp _ hq => h.length i hi _ (hF hp) _ (hF hq), hw,
    fun _ hp => h.range hz hi hps hf _ (hF hp)⟩

theorem Cover.box_sum (h : Cover z K τ C G M box) (hF : F ⊆ G) :
    wordMass F = ∑ i ∈ M, wordMass (F ∩ box i) := by
  have he : F = M.biUnion (fun i => F ∩ box i) := by
    ext ps
    constructor
    · intro hp
      obtain ⟨i, hi, hps⟩ := h.covered ps (hF hp)
      exact mem_biUnion.mpr ⟨i, hi, mem_inter.mpr ⟨hp, hps⟩⟩
    · intro hp
      obtain ⟨i, hi, hps⟩ := mem_biUnion.mp hp
      exact (mem_inter.mp hps).1
  unfold wordMass
  conv_lhs => rw [he]
  apply sum_biUnion
  intro i hi j hj hij
  exact (h.disjoint i hi j hj hij).mono (inter_subset_right) (inter_subset_right)

/-- The exceptional fraction multiplies the full-box mass constant once.
No term depends on the number of full boxes, cells, or admissible words. -/
theorem Cover.charge (h : Cover z K τ C G M box)
    (hF : F ⊆ admissible z) (hg : ∀ ps ∈ F, wordGap z ps ≤ K)
    (hθ : 0 ≤ θ) (hhard : B z ^ 2 * wordMass ((F ∩ G) ∩ H) ≤ σ)
    (hbox : ∀ i ∈ M, wordMass (((F ∩ G) \ H) ∩ box i) ≤ θ * wordMass (box i)) :
    B z ^ 2 * wordMass F ≤ τ + θ * C + σ := by
  have hsplit : wordMass F = wordMass (F \ G) + (wordMass ((F ∩ G) \ H) +
      wordMass ((F ∩ G) ∩ H)) := by
    unfold wordMass
    rw [← sum_union (disjoint_sdiff_inter (F ∩ G) H), sdiff_union_inter,
      ← sum_union (disjoint_sdiff_inter F G), sdiff_union_inter]
  have hloc : wordMass ((F ∩ G) \ H) ≤ θ * ∑ i ∈ M, wordMass (box i) := by
    rw [h.box_sum (sdiff_subset.trans inter_subset_right), Finset.mul_sum]
    exact sum_le_sum hbox
  have hb : B z ^ 2 * wordMass ((F ∩ G) \ H) ≤ θ * C := by
    refine (mul_le_mul_of_nonneg_left hloc (sq_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.total hθ
  rw [hsplit, add_assoc τ, mul_add, mul_add]
  exact add_le_add (h.defect F hF hg) (add_le_add hb hhard)

/-- A local prediction and a global stopping estimate. The finite hard set
can depend on the assignment and the box data. -/
def Captured (a z δ ξ θ σ : ℝ) (K : ℕ) (f : ℕ → ℕ)
    (G : Finset (List ℕ)) (M : Finset ι) (box : ι → Finset (List ℕ)) : Prop :=
  ∃ (e : Node → Bool) (H : Finset (List ℕ)), Profitable K a z f e ∧
    B z ^ 2 * wordMass ((failures a z δ ξ K f e ∩ G) ∩ H) ≤ σ ∧
    ∀ i ∈ M, wordMass (((failures a z δ ξ K f e ∩ G) \ H) ∩ box i) ≤
      θ * wordMass (box i)

theorem Cover.boundary (h : Cover z K τ C G M box) (hz : LargeAt K z)
    (hθ : 0 ≤ θ) (hc : Captured a z δ ξ θ σ K f G M box) :
    ∃ e : Node → Bool, Profitable K a z f e ∧
      reciprocalMass ((entries K a z f e).filter (miss f a z δ ξ K)) ≤
        (τ + θ * C + σ) / B z ^ 2 := by
  obtain ⟨e, H, hp, hh, hb⟩ := hc
  have hB : 0 < B z := div_pos (Real.log_pos hz.one_lt) (Real.log_pos hz.one_lt_w)
  refine ⟨e, hp, ?_⟩
  rw [← failure_mass hz, le_div_iff₀ (sq_pos_of_pos hB), mul_comm]
  exact h.charge (fun _ hq => (mem_failures hq hz).1)
    (fun _ hq => (mem_failures hq hz).2.2.1) hθ hh hb

/-- The geometric estimates can be provided by the source directly, while
the two remaining arithmetic estimates are taken at the actual length. -/
theorem control_of_boxes
    (h : ∀ a : ℝ, 2 ≤ a → ∀ᶠ K : ℕ in atTop, ∀ δ τ : ℝ, 0 < δ → 0 < τ →
      ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ δ ∧ ∀ᶠ z : ℝ in atTop,
        ∃ (n : ℕ) (G : Finset (List ℕ)) (M : Finset (Fin n → ℕ))
          (box : (Fin n → ℕ) → Finset (List ℕ)) (C θ : ℝ), 0 ≤ θ ∧
          θ * C ≤ τ / 3 ∧ Cover z K (τ / 3) C G M box ∧
          ∀ f : ℕ → ℕ, Captured a z δ ξ θ (τ / 3) K f G M box) :
    Control := by
  intro a ha
  filter_upwards [h a ha] with K hK
  intro δ τ hδ hτ
  obtain ⟨ξ, hx, hx', hz⟩ := hK δ τ hδ hτ
  refine ⟨ξ, hx, hx', ?_⟩
  filter_upwards [hz, eventually_LargeAt K] with z hdata hl
  obtain ⟨_, _, _, _, C, θ, hθ, hb, hgeom, hc⟩ := hdata
  intro f
  obtain ⟨e, hp, hcost⟩ := hgeom.boundary hl hθ (hc f)
  exact ⟨e, hp, hcost.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))⟩

end PrimeCover.SieveTree.Frozen
