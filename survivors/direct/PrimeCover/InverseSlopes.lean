/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.InversePeriod
public import PrimeCover.InverseScale
public import PrimeCover.InverseSample

@[expose] public section

/-! # Arithmetic sampling gives thin slope families on the actual boxes

All conditional averages are taken on the same frozen family. After the sample
is chosen, a single modulus suffices for every refinement. The admissible
slopes for every prime are then read from the hit classes of its period.
-/

noncomputable section
open Finset Filter
namespace PrimeCover.LargeModulus.Window
open Sampling SieveTree SieveTree.Frozen SieveTree.Boxes
open scoped Classical

variable {K F : ℕ} {a z ξ α ε : ℝ} {f : ℕ → ℕ} {U : Box}
  (W : Window K a z ξ α f U) {j : TestIndex K} {p q : ℕ} {S : Finset ℕ}

theorem marked_sample (hz : LargeAt K z) (hp : p ∈ W.P) (hq : q ∈ W.Q)
    (h : W.marked ε j S p q) :
    1/2 ≤ eventMass (W.node j q).available (sampleRate (w z))
      (test (small z) (W.familyAt j q) S (W.spanAt j q)
        (w z) ε (V₀ z) (coord f (p*q))) := by
  have hv := (W.bracket p hp q hq).middle
  have hm := h.2
  have he : mask (coord f (W.actual p q).path.prod) z (W.spanAt j q) =
      positions (small z) (W.spanAt j q) (coord f (W.actual p q).path.prod) := by
    ext u
    rw [mask,positions,mem_filter,mem_filter]
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
    have hlt : coord f (W.actual p q).path.prod i < i :=
      (coord_spec f hv.squarefree (small_coprime hv hz hi) (small_prime i hi).pos).1
    rw [Nat.ModEq,Nat.mod_eq_of_lt hlt,ne_comm]
  rw [he,W.actual_prod hp hq] at hm
  exact hm

theorem sample_coprime (hz : LargeAt K z) (hp : p ∈ W.P) (hq : q ∈ W.Q)
    (j : TestIndex K) (i : ℕ) (hi : i ∈ small z ∪ (W.node j q).available) :
    p.Coprime i ∧ q.Coprime i := by
  have hb := W.bracket p hp q hq
  have hc : i.Coprime (W.actual p q).path.prod := by
    rcases mem_union.mp hi with h | h
    · exact small_coprime hb.middle hz h
    · apply available_coprime hb.middle
      unfold node at h
      split at h
      · rwa [hb.right_primes]
      · rwa [← hb.left_primes]
  rw [W.actual_prod hp hq] at hc
  exact ⟨(hc.of_dvd_right (dvd_mul_right _ _)).symm, (hc.of_dvd_right (dvd_mul_left _ _)).symm⟩

private theorem thin_bound {R π : ℝ} {T : Finset ℕ} (hR : 0 < R)
    (hw : 1 < w z) (hp : (p:ℝ) ≤ R + ξ * R) (hx : ξ ≤ 1)
    (hT : modulusProd T ≤ R) (hπ : 0 ≤ π) (hsmall : 3 * w z ^ F * π ≤ 1) :
    (p + modulusProd T) * π ≤ R / w z ^ F := by
  have hl : p + modulusProd T ≤ 3 * R := by
    linarith [mul_le_mul_of_nonneg_right hx hR.le]
  refine (mul_le_mul_of_nonneg_right hl hπ).trans ?_
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans hw) F)]
  calc
    _ = R * (3 * w z ^ F * π) := by ring
    _ ≤ R := mul_le_of_le_one_right hR.le hsmall

/-- The exponent of the required slope saving can be prescribed first. -/
theorem eventual_slopes (hs : Interior.InputSieve) (K F : ℕ)
    (hK : 12 * (9:ℝ)^a + 4 ≤ K) (hα : 0 < α) (hξ : 0 < ξ)
    (hξ' : ξ ≤ 1) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ {U : Box} {f : ℕ → ℕ} (W : Window K a z ξ α f U),
      W.SampleSlopes F ε := by
  filter_upwards [Slopes.rare_test hs K F hε, Slopes.sample_scale K,
    eventually_LargeAt K, eventually_shift_le a, tendsto_w_atTop.eventually_ge_atTop 48,
    scale_power 1 hα] with z hrare hscale hz hshift hw hsmall
  intro U f W j S A hA hmark hfix
  obtain ⟨x₀,hx₀⟩ := hA
  let q₀ := x₀.2
  let E := (W.node j q₀).available
  let D := W.familyAt j q₀
  let N := W.spanAt j q₀
  let g := fun x : ℕ × ℕ => coord f (x.1*x.2)
  have hmodel : Ready z K N j.2.val E D :=
    W.ready hz (by linarith) hξ.le hξ' hK hshift.1 hshift.2 (hmark x₀ hx₀).2.1 j
  have hlen : j.2.val ≤ K+1 := Nat.le_of_lt_succ j.2.isLt
  have hpin : S ∈ NullModel.pins D := (hmark x₀ hx₀).2.2.1
  have hS := NullModel.pin_subset hmodel.subset hpin
  have hSc : S.card ≤ K+1 := by
    obtain ⟨T,hT,hsub⟩ := NullModel.mem_pins.mp hpin
    exact (card_le_card hsub).trans ((hmodel.card _ hT).trans_le hlen)
  have hm (x : ℕ × ℕ) (hx : x ∈ A) :
      1/2 ≤ eventMass E (sampleRate (w z))
        (test (small z) D S N (w z) ε (V₀ z) (g x)) := by
    obtain ⟨hp,hq,he⟩ := hmark x hx
    have ht := W.marked_sample hz hp hq he
    obtain ⟨h₁,h₂,h₃⟩ := hfix x hx x₀ hx₀
    rw [h₁,h₂,h₃] at ht
    exact ht
  obtain ⟨I,hI,hIc,hcount,hπ⟩ := Slopes.common_sample (F := F) ⟨x₀,hx₀⟩ g
    hw hmodel hS hm (hrare hmodel hlen hS)
  let G := fun b => test (small z) D S N (w z) ε (V₀ z) b I
  let T := small z ∪ (S ∪ I)
  have hT : T ⊆ small z ∪ E := union_subset_union (Subset.refl _) (union_subset hS hI)
  have hprime : ∀ i ∈ T, i.Prime := fun i hi =>
    (mem_union.mp (hT hi)).elim (small_prime i) (fun h => (hmodel.band i h).1)
  have hsize : modulusProd T ≤ scale z :=
    hscale (fun i hi => (hmodel.band i hi).2) hS hSc hI hIc
  have hR : scale z ≤ W.R := (show scale z ≤ z^α by simpa using hsmall).trans W.lower
  have hpos : 0 < W.R := (show 0 < scale z from Real.exp_pos _).trans_le hR
  refine ⟨∏ i ∈ T, i,prod_pos (fun i hi => (hprime i hi).pos),?_,
    A.filter (fun x => G (g x)), filter_subset _ _,hcount,?_⟩
  · rw [Nat.cast_prod]
    exact hsize
  intro q _
  obtain ⟨L,hL,hline⟩ := Slopes.refinement f q G hprime
    (test_local (small z) D S I N (w z) ε (V₀ z))
  refine ⟨L,?_,?_⟩
  · intro p hp
    have hnon : 0 ≤ mean T (fun x => if G x then 1 else 0) :=
      div_nonneg (sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (modulus_pos hprime).le
    exact (hL p).trans (thin_bound hpos hz.one_lt_w (W.width p hp).2 hξ'
      (hsize.trans hR) hnon hπ)
  · intro x hx hq hb
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    obtain ⟨hp,hr,_⟩ := hmark x hx
    refine hline x.1 x.2 (W.rect.prime _ hp) (W.rect.squarefree _ hr)
      (W.coprime hp hr) ?_ hq hb hg
    intro i hi
    apply W.sample_coprime hz hp hr j
    rw [(hfix x hx x₀ hx₀).1]
    exact hT hi

end PrimeCover.LargeModulus.Window
