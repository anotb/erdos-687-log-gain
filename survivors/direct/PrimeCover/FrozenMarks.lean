/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.FrozenEnvelope
public import PrimeCover.Marks
public import PrimeCover.NullModelSignal

@[expose] public section

/-! # Frozen sample marks forced by an exceptional entry

Both the sample space and the family at each endpoint are independent
of the tested pair. Its coordinate residues are used for the mask and
both count arrays. The signal is the exact event of the null model.
-/

noncomputable section
namespace PrimeCover.SieveTree.Frozen
open Finset Filter
open scoped Classical
open Sampling.NullModel

variable {f : ℕ → ℕ} {N J K m : ℕ} {a z ξ ε δ : ℝ} {u v t x : Node}

def factor (K : ℕ) : ℝ :=
  9 + (8 + 2 * ((K : ℝ) + 1)) * (2 * ((K : ℝ) + 1)) ^ (K + 1)

theorem factor_pos (K : ℕ) : 0 < factor K := by unfold factor; positivity

theorem error_le (hz : LargeAt K z) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ δ) (hw : 1 / w z ≤ δ) (hm : m ≤ K + 1) :
    error δ (rounding ξ z) ξ (2 * ((K : ℝ) + 1)) z m ≤ δ * factor K := by
  have hpos := zero_lt_one.trans hz.one_lt_w
  have hround : rounding ξ z ≤ 8 * δ := by
    unfold rounding
    rw [show 5 / w z = 5 * (1 / w z) by ring]
    linarith
  refine (error_mono δ (show 0 ≤ rounding ξ z by unfold rounding; positivity) hξ
    (show 1 ≤ 2 * ((K : ℝ) + 1) by linarith [Nat.cast_nonneg (α := ℝ) K]) hpos hm).trans ?_
  unfold error factor
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left (show 1 + rounding ξ z ≤ 9 by linarith) hδ.le
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hξ' hw)
    (show 0 ≤ (K : ℝ) + 1 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (add_le_add hround h₂)
    (show 0 ≤ (2 * ((K : ℝ) + 1)) ^ (K + 1) by positivity)
  exact (add_le_add h₁ h₃).trans_eq (by ring)

/-- Constants are fixed before the width of the bins and the choice of z. -/
def tolerance (K : ℕ) (ε : ℝ) : ℝ := min 1 (ε / factor K)

theorem tolerance_pos (K : ℕ) (hε : 0 < ε) : 0 < tolerance K ε :=
  lt_min zero_lt_one (div_pos hε (factor_pos K))

theorem Bracket.exceptional (h : Bracket f z ξ K (lengthAt a z) u v t)
    (hz : LargeAt K z) (hw : 2 ≤ w z) (hε : 0 < ε) (hξ : 0 ≤ ξ)
    (hξ' : ξ ≤ tolerance K ε) (hw' : 1 / w z ≤ tolerance K ε)
    (he : Exceptional K a z ε f v) :
    ∃ m ≤ K + 1, ¬ endpoint f z (tolerance K ε) v u (lower (lengthAt a z) u) m ∨
      ¬ endpoint f z (tolerance K ε) v t (upper (lengthAt a z) t) m := by
  obtain ⟨m, hm, hgap⟩ := he
  have hδ := tolerance_pos K hε
  have hδ' : tolerance K ε ≤ 1 := min_le_left _ _
  have hle : tolerance K ε * factor K ≤ ε :=
    (le_div_iff₀ (factor_pos K)).mp (min_le_right _ _)
  refine ⟨m, hm, ?_⟩
  by_contra! hpass
  exact hgap.not_ge ((h.single hz hw hξ (hξ'.trans hδ') hδ.le hpass.1 hpass.2).trans
    (mul_le_mul_of_nonneg_right ((error_le hz hδ hδ' hξ hξ' hw' hm).trans hle)
      (show 0 ≤ sieveMass a z v by have := V₀_pos z; unfold sieveMass mass; positivity)))

/-- A pinned or basic signal in the precise coordinates of the sampling law. -/
def markedAt (f : ℕ → ℕ) (z δ : ℝ) (v x : Node) (J m : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∃ T ∈ family f z m x, S ⊆ T) ∧
    1 / 2 ≤ alarm x.available (family f z m x) S (mask (coord f v.path.prod) z J)
      J (w z) δ (V₀ z) (coord f v.path.prod)

theorem hits_row (hi : Included f z N v) (hx : v.available = x.available) (m : ℕ)
    (A : Finset ℕ) :
    hits (coord f v.path.prod) A (family f z m x) =
      ∑ T ∈ family f z m x, row A (coord f v.path.prod) T := by
  refine sum_congr rfl ?_
  intro T hT
  obtain ⟨ps, y, hy, _, rfl⟩ := mem_family.mp hT
  unfold row Sampling.NullModel.hits
  congr 2
  ext j
  simp only [mem_filter]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => ?_
  have hav : p ∈ v.available := hx.symm ▸ hy.available p (List.mem_toFinset.mp hp)
  have hlt := (coord_spec f hi.squarefree (available_coprime hi hav) (hi.available_prime hav).pos).1
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, eq_comm]

theorem eventual_markedAt (K : ℕ) (hδ : 0 < δ) :
    ∀ᶠ z : ℝ in atTop, ∀ {f : ℕ → ℕ} {N m J : ℕ} {v x : Node},
    Included f z N v → v.available = x.available → 0 < x.path.prod → m ≤ K + 1 →
    Ready z K J m x.available (family f z m x) →
    ¬ endpoint f z δ v x J m → markedAt f z δ v x J m := by
  filter_upwards [eventual_mark K hδ, eventually_LargeAt K] with z hm hz
  intro f N m J v x hi hx hp hlen hr hfail
  have hJ : 0 < (J : ℝ) := (pow_pos (zero_lt_one.trans hz.one_lt_w) _).trans_le hr.length_min
  have hμ := mul_pos hJ (V₀_pos z)
  let A := mask (coord f v.path.prod) z J
  refine hm (c := row A (coord f v.path.prod)) (d := row (range J) (coord f v.path.prod))
    hr.band hr.subset (fun _ ht => (hr.card _ ht).trans_le hlen)
    (fun _ _ => Nat.cast_nonneg _) ?_ hμ ?_
  · intro T _
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _
      (show A ⊆ range J from filter_subset _ _)))
  · unfold endpoint Pass at hfail
    rw [hits_row hi hx] at hfail
    unfold Sampling.reciprocalSum
    rw [family_harmonic f z m x hp]
    exact lt_of_not_ge hfail

/-- The depth and the chosen endpoint may depend on the tested pair. -/
def pairMarked (f : ℕ → ℕ) (a z δ : ℝ) (K : ℕ) (v u t : Node) : Prop :=
  ∃ m ≤ K + 1, markedAt f z δ v u (lower (lengthAt a z) u) m ∨
    markedAt f z δ v t (upper (lengthAt a z) t) m

/-- Includes an entry with no eligible box. Finding a single unmarked
bracket suffices to discharge the entry. -/
def miss (f : ℕ → ℕ) (a z δ ξ : ℝ) (K : ℕ) (v : Node) : Prop :=
  ∀ u t : Node, Bracket f z ξ K (lengthAt a z) u v t → pairMarked f a z δ K v u t

theorem exceptional_miss (hK : 12 * (9 : ℝ) ^ a + 4 ≤ K) (hε : 0 < ε)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ tolerance K ε) :
    ∀ᶠ z : ℝ in atTop, ∀ f : ℕ → ℕ, ∀ v : Node, Exceptional K a z ε f v →
      miss f a z (tolerance K ε) ξ K v := by
  have hδ := tolerance_pos K hε
  filter_upwards [eventual_markedAt K hδ, eventually_LargeAt K, eventually_shift_le a,
    tendsto_w_atTop.eventually (eventually_ge_atTop 8),
    tendsto_w_atTop.eventually (eventually_ge_atTop (1 / tolerance K ε))]
    with z hm hz hshift hw hw'
  have hwt : 1 / w z ≤ tolerance K ε := by
    rw [div_le_iff₀ (zero_lt_one.trans hz.one_lt_w), mul_comm]
    exact (div_le_iff₀ hδ).mp hw'
  intro f v he u t h
  obtain ⟨m, hlen, hfail⟩ := h.exceptional hz (by linarith) hε hξ hξ' hwt he
  obtain ⟨hlo, hhi⟩ := h.both hz hw hξ (hξ'.trans (min_le_left _ _)) hK hshift.1 hshift.2 m
  exact ⟨m, hlen, hfail.imp
    (hm h.middle h.left_primes.symm (h.left.safe hz).prod_pos hlen hlo)
    (hm h.middle h.right_primes (h.right.safe hz).prod_pos hlen hhi)⟩

/-- Sufficient statistical assertion on frozen cells, with a freely
chosen positive width below the specified tolerance. -/
def Control : Prop :=
  ∀ a : ℝ, 2 ≤ a → ∀ᶠ K : ℕ in atTop, ∀ δ τ : ℝ, 0 < δ → 0 < τ →
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ δ ∧ ∀ᶠ z : ℝ in atTop, ∀ f : ℕ → ℕ, ∃ e : Node → Bool,
      Profitable K a z f e ∧
      reciprocalMass ((entries K a z f e).filter (miss f a z δ ξ K)) ≤ τ / B z ^ 2

theorem boundary_of_frozen (h : Control) : BoundaryControl := by
  intro a ha
  filter_upwards [h a ha, eventually_ge_atTop ⌈12 * (9 : ℝ) ^ a + 4⌉₊] with K hK hlarge
  intro ε τ hε hτ
  obtain ⟨ξ, hξ, hξ', htest⟩ := hK (tolerance K ε) τ (tolerance_pos K hε) hτ
  filter_upwards [htest, exceptional_miss (Nat.ceil_le.mp hlarge) hε hξ.le hξ']
    with z hz hmiss
  intro f
  obtain ⟨e, he, hb⟩ := hz f
  refine ⟨e, he, le_trans ?_ hb⟩
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro v hv
  obtain ⟨hi, hfail⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hi, hmiss f v hfail⟩

theorem cuts_of_frozen (hs : Interior.InputSieve) (ht : Interior.InputTail)
    (h : Control) {c : ℝ} (hc : 0 < c) : CutEstimates c :=
  cutEstimates_of_boundary hs ht (boundary_of_frozen h) hc

end PrimeCover.SieveTree.Frozen
