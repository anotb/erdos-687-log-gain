/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusBox

@[expose] public section

/-! # One inverse test and the harmonic loss from the two height ranges -/
noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus
open Sampling SieveTree SieveTree.Frozen SieveTree.Boxes
open scoped Classical

abbrev RationalList := Finset (ℤ × ℕ)

def selectedList (L J : RationalList) (S : Finset ℕ) := if S = ∅ then L else J
def loss (z σ : ℝ) (M : ℕ) (S : Finset ℕ) : ℝ :=
  if S = ∅ then σ else 1 / w z ^ M
def pinPower (K : ℕ) := 2 * (K+10) + 1
def transferPower (K : ℕ) := pinPower K + (K + 10)

namespace Window

variable {K : ℕ} {a z ξ α ε σ β C B₀ : ℝ} {f : ℕ → ℕ} {U : Box}
  {W : Window K a z ξ α f U} {L J : RationalList}

def supported (W : Window K a z ξ α f U) (r : ℤ × ℕ) :=
  0 < r.2 ∧ Int.gcd r.1 r.2 = 1 ∧ |(r.1 : ℝ)| ≤ W.V * W.R * scale z ^ 10

def captures (W : Window K a z ξ α f U) (r : ℤ × ℕ) (p q : ℕ) :=
  aligns f r.1 r.2 p ∧ ((r.2 * exceptionalFactor f r.1 r.2 q : ℕ) : ℝ) ≤ W.R * scale z ^ 10

/-- The two inverse lists are fixed on a full box, before selecting
the endpoint, depth or pin. There is no height truncation in this input. -/
structure Inverse (W : Window K a z ξ α f U) (ε σ B₀ : ℝ) (L J : RationalList) : Prop where
  basic : (L.card : ℝ) ≤ B₀
  pinned : (J.card : ℝ) ≤ w z ^ pinPower K
  support : ∀ r ∈ L ∪ J, W.supported r
  failure : ∀ j : TestIndex K, ∀ S ∈ allPins z K,
    weighted W.P W.Q (fun p q => W.marked ε j S p q ∧
      ¬ ∃ r ∈ selectedList L J S, W.captures r p q) ≤ loss z σ (K+10) S * volume U

def pointwise (W : Window K a z ξ α f U) (ε C β : ℝ) : Prop :=
  ∀ q ∈ W.Q, ∀ r, W.supported r →
    ((r.2 * exceptionalFactor f r.1 r.2 q : ℕ) : ℝ) ≤ W.R * scale z ^ 10 →
    w z ^ C < height W.R q f r.1 r.2 →
    ∀ j : TestIndex K, ∀ S ∈ NullModel.pins (W.familyAt j q),
    ((pinMarks W.P q r.2 r.1 f (W.node j q) (W.spanAt j q) j.2.val z ε S).card : ℝ)
      / W.P.card ≤ loss z β (transferPower K) S

theorem eventual_pointwise (hs : Interior.InputSieve)
    (K : ℕ) (hK : 12 * (9 : ℝ) ^ a + 4 ≤ K)
    (hε : 0 < ε) (hβ : 0 < β) (hα : 0 < α) {A₀ : ℝ} (hA₀ : 0 < A₀) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
      Transfer K (transferPower K) α ξ ε →
      ∀ᶠ z : ℝ in atTop, ∀ {U : Box} {f : ℕ → ℕ} (W : Window K a z ξ α f U) (C : ℝ),
        (∀ d : Bin, d.R = W.R → d.ξ = ξ → d.SmallInput C ζ A₀ ε z K (transferPower K)) →
        W.pointwise ε C β := by
  let M := transferPower K
  obtain ⟨ζ,hζ,hζ',ht⟩ := SmallModulus.transfer hs K M hε hβ hA₀
  refine ⟨ζ,hζ,hζ',?_⟩
  intro ξ hξ hξ' hL
  have hb := (tendsto_w_atTop.eventually_ge_atTop (1 / β))
  filter_upwards [hL, ht, eventual_geometry K hα, eventually_LargeAt K, eventually_shift_le a,
    tendsto_w_atTop.eventually_ge_atTop 8,hb] with z hL ht hg hz hshift hw hb
  intro U f W C hinput q hq r hr hmax hheight j S hS
  obtain ⟨A,D⟩ := r
  obtain ⟨hD,hr,hA⟩ := hr
  have hR := (Real.one_lt_rpow hz.one_lt hα).trans_le W.lower
  have h₀ := zero_lt_one.trans hR
  have hready := W.ready hz hw hξ.le hξ' hK hshift.1 hshift.2 hq j
  have hm : j.2.val ≤ K + 1 := Nat.le_of_lt_succ j.2.isLt
  have hP : ∀ p ∈ W.P, p.Prime ∧ W.R < (p : ℝ) ∧ (p : ℝ) ≤ W.R + ξ * W.R ∧ p.Coprime q :=
    fun p hp => ⟨W.rect.prime p hp,(W.width p hp).1,(W.width p hp).2,W.coprime hp hq⟩
  have hN := W.observed hz hq j
  by_cases hsmall : ((D * exceptionalFactor f A D q : ℕ) : ℝ) ≤ W.R ^ (4/5 : ℝ)
  · have hA' : |(A : ℝ)| ≤ q * W.R * scale z ^ 11 := by
      have hp : 0 < scale z := Real.exp_pos _
      have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (W.size q hq) h₀.le) (pow_nonneg hp.le 10)
      exact hA.trans (hl.trans_eq (by ring))
    exact small_point K M ⟨hg.1,hg.2.1,hg.2.2.trans W.lower⟩ hinput ht hR hξ hξ'
      W.population hP (W.rect.squarefree q hq) hN hD hr hA' hsmall hheight hready hm hS
  · have hh := hL W.P W.R W.V q D A f (W.node j q) (W.spanAt j q) j.2.val
      W.lower W.population hP (W.rect.squarefree q hq) hN hD hr (W.size q hq) hA
      (le_of_not_ge hsmall) hmax hready hm
    refine le_trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (pinMarks_sub _ _ _ _ _ _ _ _ _ _ S)))
      (Nat.cast_nonneg _)) (hh.trans ?_)
    unfold loss
    split
    · have hw' := zero_lt_one.trans hz.one_lt_w
      have hm : M ≠ 0 := by unfold M transferPower; omega
      rw [div_le_iff₀ (pow_pos hw' _),mul_comm]
      exact (div_le_iff₀ hβ).mp (hb.trans (le_self_pow₀ hz.one_lt_w.le hm))
    · exact le_rfl

theorem test_bound (hw : 1 < w z) (hz : LargeAt K z)
    (hR : 0 < W.R) (hξ : ξ ≤ 1) (hβ : 0 < β)
    (hi : W.Inverse ε σ B₀ L J) (hp : W.pointwise ε C β)
    (j : TestIndex K) (S : Finset ℕ) (hS : S ∈ allPins z K) :
    weighted W.P W.Q (fun p q => W.marked ε j S p q ∧ ¬hard a z C f (L ∪ J) (W.word p q)) ≤
      (loss z σ (K+10) S + 2 * ((selectedList L J S).card : ℝ) *
        loss z β (transferPower K) S) * volume U := by
  let A := selectedList L J S
  let H := fun (r : ℤ × ℕ) p q => W.marked ε j S p q ∧ W.captures r p q ∧
    w z ^ C < height W.R q f r.1 r.2
  have hsub : A ⊆ L ∪ J := by
    unfold A selectedList
    split
    · exact subset_union_left
    · exact subset_union_right
  have hδ : 0 ≤ loss z β (transferPower K) S := by
    have hw₀ := zero_lt_one.trans hw
    unfold loss
    split <;> positivity
  have hP (p) (h : p ∈ W.P) : W.R < (p : ℝ) ∧ (p : ℝ) ≤ 2 * W.R := by
    have he := W.width p h
    exact ⟨he.1,by nlinarith [he.2]⟩
  have hcount (r) (hr : r ∈ A) : weighted W.P W.Q (H r) ≤
      2 * loss z β (transferPower K) S * volume U := by
    refine weighted_count W.rect hR hδ hP ?_
    intro q hq
    let _ : DecidablePred (fun p => H r p q) := fun p => Classical.propDecidable _
    let F := W.P.filter fun p => H r p q
    by_cases he : F.Nonempty
    · obtain ⟨p,ht⟩ := he
      obtain ⟨_,hmark,hcap,hbig⟩ := mem_filter.mp ht
      refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
        (Nat.cast_nonneg _)) (hp q hq r (hi.support r (hsub hr)) hcap.2 hbig j S hmark.1)
      intro i h
      rw [mem_filter] at h
      obtain ⟨hi',hm,ha,_⟩ := h
      exact mem_filter.mpr ⟨hi', ha.1.coprime (W.rect.prime i hi') (hi.support r (hsub hr)).2.1,
        ha.1,W.actual i q, W.actual_prod hi' hq, hm⟩
    · change (F.card : ℝ) / _ ≤ _
      simpa [not_nonempty_iff_eq_empty.mp he] using hδ
  rw [add_mul]
  refine le_trans (weighted_union (G := fun p q => ∃ r ∈ A, H r p q) ?_)
    (add_le_add (hi.failure j S hS) ?_)
  · intro p hp q hq he
    by_cases h : ∃ r ∈ A, W.captures r p q
    · obtain ⟨r,hr,ha⟩ := h
      have hv := hi.support r (hsub hr)
      refine Or.inr ⟨r,hr,he.1,ha,lt_of_not_ge ?_⟩
      exact fun hl => he.2 ⟨r,hsub hr,W.witness_of_short hz hp hq hR hv.1 hv.2.1 ha.1 hl⟩
    · exact Or.inl ⟨he.1,h⟩
  · refine (weighted_cover A H (fun _ _ _ _ h => h)).trans ((sum_le_sum hcount).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul]
    unfold A
    ring

end Window
end PrimeCover.LargeModulus
