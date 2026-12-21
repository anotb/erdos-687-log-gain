/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Upstream.BoundedLists
public import Upstream.InverseGeometry
public import Upstream.FrozenActive
public import OAI.NumberTheory.Jacobsthal.Estimates.SourceExtensionScale

@[expose] public section

/-! # A fixed pair of endpoint tests per cofactor grid cell

Only the geometry of the reference boxes is used to form the grid.
The endpoints come from the cell extrema at the actual counting length.
Their choice is simultaneous in the cofactor, so the same two tests are
used at every point of each cell, independently of the sampled prime.
-/
noncomputable section
open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosCofactorChoices ErdosSubsetWord SingletonBinSelection FiniteBoxWordMass
open ErdosInverseCells ErdosInverseBoxHeight ErdosInverseEuler ErdosInversePrimeBin
open ErdosCorrectionLimit ErdosSourceReferenceMargin
open LogarithmicBinScale LogarithmicBinPartition LogarithmicBinEndpoints
open scoped Classical
namespace PrimeCover.SieveTree.Frozen.Source
open Boxes LargeModulus Interior

variable {K : ℕ} {a z C α ξ τ D : ℝ} {U : Box}

/-- It is enough to have the geometric conclusions of a cover. For
arbitrary C and α the defect is bounded here by all admissible words,
without any claim that the regular set has high relative mass. -/
private theorem eventual_geometric_cover (hK : 3 ≤ (K : ℝ)) (hC : 1 ≤ C)
    (hx : 0 < ξ) (hsmall : 2*C*ξ ≤ 1) (α : ℝ) :
    ∀ᶠ z : ℝ in atTop, ∀ hz : LargeAt K z, ∀ ht : w z < z,
      ∃ τ D, Cover z K τ D (regular hz ht hx C (rangeLimit K) α)
        (indices hz ht hx C (rangeLimit K) α) (full z ξ) := by
  obtain ⟨D,B₀,W,_,_,_,htotal⟩ := ActualSafeBoxMass.uniform_safe_box_mass K hK
  filter_upwards [actual_root_eventually (1/100), rootB_tendsto.eventually_ge_atTop B₀,
    tendsto_w_atTop.eventually_ge_atTop W,
    (Real.tendsto_log_atTop.comp tendsto_w_atTop).eventually_ge_atTop 1]
    with z hroot hb hw hlog
  intro hz ht
  obtain ⟨_, _, hcomp, hlo, hhi, _, hcons⟩ := hroot
  refine ⟨B z ^ 2 * wordMass (admissible z), D, full_cover hz ht hx hC hcomp hlog hsmall ?_ ?_⟩
  · intro F hF _
    exact mul_le_mul_of_nonneg_left (wordMass_mono (sdiff_subset.trans hF)) (sq_nonneg _)
  · exact htotal (B z) (w z) z hb hw hz.one_lt_w ht ξ C hx (zero_le_one.trans hC)
      hcomp hsmall (origin z) rfl hlo hhi hcons rfl rfl (source_power hz)

private theorem eventual_inflation (hC : 1 ≤ C) (hx : 0 < ξ) (hx1 : ξ ≤ 1) :
    ∀ᶠ z : ℝ in atTop, (1+ξ)^(C*Real.log (B z)) ≤ LargeModulus.scale z := by
  filter_upwards [rootB_tendsto.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_w_atTop).eventually_ge_atTop 1,
    log_pow_le_sourceZ ⌈C⌉₊ 1 zero_lt_one] with z hb hl hw hs
  rw [Real.rpow_one] at hs
  have hB : B z ≤ Real.log z := div_le_self (zero_le_one.trans hl) hw
  have hc := zero_le_one.trans hC
  exact (bin_inflation_le_power hb hc hx.le hx1).trans
    ((Real.rpow_le_rpow (zero_le_one.trans hb) hB hc).trans
      ((Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil C)).trans (by
        rw [Real.rpow_natCast]; exact hs)))


private theorem eventual_cell_extrema (ha : 2 ≤ a) (hK : 3*(a+12) ≤ (K : ℝ)) (ξ : ℝ) :
    ∀ᶠ z : ℝ in atTop, ∀ f : ℕ → ℕ, ∃ lo hi : Box → Node,
      ∀ X : Box, Cell z ξ K X → ∀ ps ∈ X,
        Bracket f z ξ K (lengthAt a z) (lo X) (restore f z (lengthAt a z) ps) (hi X) := by
  filter_upwards [eventual_brackets ha hK] with z hb
  intro f
  have h : ∀ X : Box, ∃ lo hi : Node, Cell z ξ K X → ∀ ps ∈ X,
      Bracket f z ξ K (lengthAt a z) lo (restore f z (lengthAt a z) ps) hi := by
    intro X
    by_cases hx : Cell z ξ K X
    · obtain ⟨lo, _, hi, _, hbr⟩ := hb ξ X hx
      exact ⟨_, _, fun _ => hbr f⟩
    · exact ⟨restore f z (lengthAt a z) [], restore f z (lengthAt a z) [], fun h => (hx h).elim⟩
  choose lo hi hbr using h
  exact ⟨lo,hi,hbr⟩

private theorem cofactor_range {m : Fin (binCount (w z) z ξ) → ℕ}
    (hw : 0 < w z) (ht : w z < z) (hx : 0 < ξ)
    (hm : ((∑ j, m j : ℕ) : ℝ) ≤ C*Real.log (B z))
    {q : ℕ} (hq : q ∈ cofactorChoices (actualBins z ξ) m) :
    1 ≤ cofactorScale z ξ m / (q : ℝ) ∧
      cofactorScale z ξ m / (q : ℝ) ≤ (1+ξ)^(C*Real.log (B z)) := by
  have hqp : 0 < (q : ℝ) := Nat.cast_pos.mpr (actual_cofactor_positive hw ht hx m q hq)
  obtain ⟨h₁,h₂⟩ := actual_cofactor_range hw ht hx m q hq
  refine ⟨(one_le_div hqp).mpr h₂, ?_⟩
  have hpow := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + ξ by linarith) hm
  rw [Real.rpow_natCast] at hpow
  apply le_trans _ hpow
  rw [div_le_iff₀ hqp, mul_comm]
  exact (div_le_iff₀ (by positivity)).mp h₁

private theorem length_reference (z : ℝ) : lengthAt 2 z = sourceY z := by
  simp only [lengthAt, PrimeCover.scale, sourceY, Real.rpow_ofNat]

private theorem length_bounds {p q : ℕ} {lo hi : Node} {f : ℕ → ℕ}
    (ha : 2 ≤ a) (hz : LargeAt K z) (hl : 1 ≤ Real.log z)
    (hb : Bracket f z ξ K (lengthAt a z) lo
      (restore f z (lengthAt a z) (pairWord p q)) hi)
    (hprod : (pairWord p q).prod = p*q)
    (hg : wordGap z (pairWord p q) ≤ (K : ℝ) + 1) :
    p*q ≤ sourceY z ∧
      Real.logb (w z) ((sourceY z : ℝ) / ((p : ℝ)*q)) ≤ (K:ℝ)+2 := by
  have hp := (bracket_prod hz hb).trans (length_le_reference ha hl)
  rw [restore_prod,hprod,length_reference] at hp
  rw [wordGap,hprod,Nat.cast_mul,length_reference] at hg
  refine ⟨hp, ?_⟩
  unfold Real.logb
  linarith

set_option maxHeartbeats 1400000 in
private theorem build_window (ha : 2 ≤ a) (hα : 0 < α) (hz : LargeAt K z)
    (ht : w z < z) (hx : 0 < ξ) (hlog : 1 ≤ Real.log z)
    (hK : (K : ℝ) + 1 ≤ (w z) ^ ((1/4 : ℝ))) (hscale : (w z) ^ ((1/4 : ℝ)) ≤ α * B z)
    (h : Cover z K τ D (regular hz ht hx C (rangeLimit K) α)
      (indices hz ht hx C (rangeLimit K) α) (full z ξ))
    (htheta : ξ/4 ≤ effectiveWidth (w z) z ξ)
    (hinflate : (1+ξ)^(C*Real.log (B z)) ≤ LargeModulus.scale z)
    (hpop : ∀ R : ℝ, z^α ≤ R →
      ξ*R/(16*Real.log R) ≤ ((primeBin R (effectiveWidth (w z) z ξ)).card : ℝ))
    (f : ℕ → ℕ) (u t : Box → Node) (hu : U ∈ relevant hz ht hx C α)
    (hbt : ∀ X : Box, Cell z ξ K X → ∀ ps ∈ X,
        Bracket f z ξ K (lengthAt a z) (u X) (restore f z (lengthAt a z) ps) (t X)) :
    ∃ W : Window K a z ξ (α/2) f U, Geometry W C := by
  obtain ⟨m, _, i, rfl, hone, hsum, hn, hbig, hlo, hhi⟩ := active_isolated hz ht hx hK hscale hu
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
  let tag := grid f z ξ K d
  let F := fun q => Q.filter fun r => tag r = tag q
  let X := fun q => productWords (P i) (F q) pairWord
  have hsub (q : ℕ) : F q ⊆ Q := filter_subset _ _
  have hmem (q : ℕ) (hq : q ∈ Q) : q ∈ F q := mem_filter.mpr ⟨hq,rfl⟩
  have hcell (q : ℕ) (hq : q ∈ Q) : Cell z ξ K (X q) :=
    (rectangular_cell (f := f) h hz ht hx m i hu hone hbig hn (hsub q)
      ⟨q, hmem q hq⟩ (fun _ hr _ hs => (mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm)).1
  have hrect : Rectangle z ξ K (full z ξ m) (P i) Q pairWord :=
    ⟨hn,hQ,he,fun _ hp _ hq => (pair_data hP hd hone hp hq).2,pair_inj hP hd hone,
      hP i,fun q hq => actual_cofactor_squarefree hw ht hx d q hq,
      fun q hq => ⟨F q,hsub q,hmem q hq,hcell q hq⟩⟩
  have hbr : ∀ p ∈ P i, ∀ q ∈ Q, Bracket f z ξ K (lengthAt a z)
      (u (X q)) (restore f z (lengthAt a z) (pairWord p q)) (t (X q)) := by
    intro p hp q hq
    exact hbt _ (hcell q hq) _ (mem_productWords.mpr ⟨p,hp,q,hmem q hq,rfl⟩)
  have hds : ((∑ j, d j : ℕ) : ℝ) ≤ C*Real.log (B z) := by
    apply le_trans _ hsum
    apply Nat.cast_le.mpr
    apply sum_le_sum
    intro j _
    simp only [d, eraseMultiplicity]
    split <;> simp
  have hrange := fun q (hq : q ∈ Q) => cofactor_range hw ht hx hds hq
  have hsize (q : ℕ) (hq : q ∈ Q) : cofactorScale z ξ d ≤ q * LargeModulus.scale z := by
    have hqp : 0 < (q : ℝ) := Nat.cast_pos.mpr (actual_cofactor_positive hw ht hx d q hq)
    rw [mul_comm]
    exact (div_le_iff₀ hqp).mp ((hrange q hq).2.trans hinflate)
  let R := LogarithmicBinEndpoints.lower (w z) z ξ i
  have hR : 0 < R := endpoint_pos hw i.1
  have hθ := effectiveWidth_le hw ht hx
  have hb := fun p (hp : p ∈ P i) =>
    (mem_primeBin hR.le (effectiveWidth_pos hw ht hx).le p).mp hp
  have hwidth (p : ℕ) (hp : p ∈ P i) : R < (p : ℝ) ∧ (p : ℝ) ≤ R + ξ * R := by
    obtain ⟨_, hleft, hright⟩ := hb p hp
    exact ⟨hleft, hright.trans (by nlinarith [mul_le_mul_of_nonneg_right hθ hR.le])⟩
  have hupper : R ≤ z ^ ((1:ℝ)/100) := by
    obtain ⟨p,hp⟩ := hn
    exact (hb _ hp).2.1.le.trans ((hb _ hp).2.2.trans hhi)
  have hlower : z ^ (α/2) ≤ R :=
    (Real.rpow_le_rpow_of_exponent_le hz.one_lt.le (by linarith : α/2 ≤ α)).trans hlo
  let W : Window K a z ξ (α/2) f (full z ξ m) :=
    ⟨P i,Q,pairWord,hrect,R,cofactorScale z ξ d,u ∘ X,t ∘ X,hbr,
      hlower,hwidth,hsize,hpop _ hlo⟩
  refine ⟨W,⟨_,htheta,hθ,rfl⟩,hupper,?_,hrange,d,rfl,rfl,hds,?_⟩
  · intro p hp q hq
    have hg := (h.active_range hu).2.2 _ (pair_data hP hd hone hp hq).1
    exact length_bounds ha hz hlog (hbr p hp q hq) (hrect.prod p hp q hq) hg.2
  · intro q _ r _ htag
    have hqr : tag q = tag r := htag
    have hX : X q = X r := by simp only [X,F,hqr]
    exact ⟨congrArg u hX, congrArg t hX⟩

/-- Every relevant full box admits an isolated-bin window and a common
geometric description of its two endpoint families. -/
theorem eventual_window (ha : 2 ≤ a) (hK : 3*(a+12) ≤ (K : ℝ))
    (hC : 1 ≤ C) (hα : 0 < α) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, ∀ hx : 0 < ξ, ξ ≤ ξ₀ →
      ∀ᶠ z : ℝ in atTop, ∀ hz : LargeAt K z, ∀ ht : w z < z,
        (w z)^((1/4:ℝ)) ≤ α * B z →
        ∀ f : ℕ → ℕ, ∀ U ∈ relevant hz ht hx C α,
          ∃ W : Window K a z ξ (α/2) f U, Geometry W C := by
  have hc := zero_lt_one.trans_le hC
  refine ⟨min 1 (1/(2*C)), by positivity, ?_⟩
  intro ξ hx hξ
  obtain ⟨hx1,hsmall⟩ := le_min_iff.mp hξ
  have hsm : 2*C*ξ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hsmall
  have hK3 : 3 ≤ (K:ℝ) := by linarith
  filter_upwards [eventual_geometric_cover hK3 hC hx hsm α,
    eventual_inflation hC hx hx1, eventual_cell_extrema ha hK ξ,
    source_span_geometry, ErdosVarianceSmallModel.source_model_population α ξ hα hx hx1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_w_atTop).eventually_ge_atTop
      ((K:ℝ)+1)] with z hcover hinf hcells hspan hp hlog htop
  intro hz ht hscale f U hu
  obtain ⟨_,_,h⟩ := hcover hz ht
  obtain ⟨u,t,hbt⟩ := hcells f
  have hw := zero_lt_one.trans hz.one_lt_w
  have hθ := effectiveWidth_ge_quarter hw ht hx hx1 (hspan.2.2 ξ hx hx1)
  exact build_window ha hα hz ht hx hlog htop hscale h hθ hinf
    (fun R hR => (hp R _ hR hθ (effectiveWidth_le hw ht hx)).2.2) f u t hu hbt

end PrimeCover.SieveTree.Frozen.Source
