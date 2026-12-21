/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.SmallModulusCoordinates

@[expose] public section

/-! # Domination of the small-modulus comparison law

A pattern records p modulo the coprime part, the integer m, and the hit
coordinates themselves at the exceptional primes. Recording hits in
place of k keeps the two families of prime coordinates separate. For
fixed m the change preserves the prime fibre modulus H T₀ T₁.
-/

open Finset
noncomputable section
namespace PrimeCover.Sampling
namespace SmallModulus
open scoped Classical
open NullModel LargeModulus

variable {d : Bin} {p a b : ℕ} {B P U V T : Finset ℕ} {M : Finset ℤ} {X z l r A : ℝ}

abbrev Point (U V : Finset ℕ) := (ℕ × ℤ) × Assignment U × Assignment V

def patterns (U V : Finset ℕ) (b : ℕ) (M : Finset ℤ) : Finset (Point U V) :=
  (units b ×ˢ M) ×ˢ (draws U ×ˢ draws V)

def record (d : Bin) (U V : Finset ℕ) (b p : ℕ) : Point U V :=
  ((p%b, d.m p), (fun i => d.input p i.val), (fun i => d.input p i.val))

def readPoint (d : Bin) (U V : Finset ℕ) (x : Point U V) : Classes :=
  let c := decode d.H (offset d x.1.1) x.1.2
  replace U V (c,c) (extend U x.2.1, extend V x.2.2)

def model (d : Bin) (U V : Finset ℕ) (b : ℕ) (M : Finset ℤ) (hX : 0 ≤ X) : Law :=
  (rows (units b) M (fun u => decode d.H (offset d u)) hX).adjoin U V

theorem model_prob (d : Bin) (hdis : Disjoint U V) (b : ℕ) (M : Finset ℤ)
    (hX : 0 ≤ X) (G : Classes → Prop) :
    (model d U V b M hX).prob G =
    ((patterns U V b M).filter (fun x => G (readPoint d U V x))).card *
      (X / ((rad (U ∪ V):ℝ) * b.totient)) := by
  have he : (rad (U ∪ V):ℝ) = modulusProd U * modulusProd V := by
    rw [cast_rad, modulusProd, prod_union hdis, modulusProd,modulusProd]
  simp only [model, Law.prob, Law.adjoin, Law.uniform, rows, Law.finite, mean]
  conv_rhs => rw [he, natCast_card_filter, patterns, sum_product, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [sum_product, sum_mul]
  rw [card_units]
  simp only [div_eq_mul_inv, sum_mul, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  let e := if G (readPoint d U V (u,x,y)) then (1:ℝ) else 0
  change X * (b.totient:ℝ)⁻¹ * (e * (modulusProd V)⁻¹ * (modulusProd U)⁻¹) =
    e * (X * (modulusProd U * modulusProd V * (b.totient:ℝ))⁻¹)
  ring

theorem record_mem (_hp : p ∈ d.P) (hb : 0 < b) (hpb : p.Coprime b)
    (hel : d.Eligible (U ∪ V)) (hm : d.m p ∈ M) :
    record d U V b p ∈ patterns U V b M := by
  refine mem_product.mpr ⟨mem_product.mpr ⟨residue_unit hb hpb,hm⟩,
    mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
      Fintype.mem_piFinset.mpr fun i => ?_⟩⟩
  · exact mem_range.mpr (input_lt d p (hel i (mem_union_left _ i.property)).1)
  · exact mem_range.mpr (input_lt d p (hel i (mem_union_right _ i.property)).1)

theorem read_record (hp : p ∈ d.P) (hb : 0 < b) (hpb : p.Coprime b)
    (he : d.Eligible (B ∪ P))
    (hdiv : ∀ i ∈ B \ U ∪ (P \ V), i ∣ b)
    (hcop : ∀ i ∈ B \ U ∪ (P \ V), d.H.Coprime i) :
    (∀ i ∈ B, (readPoint d U V (record d U V b p)).1 i = d.input p i) ∧
    (∀ i ∈ P, (readPoint d U V (record d U V b p)).2 i = d.input p i) := by
  have hreg (i) (hi : i ∈ B \ U ∪ (P \ V)) :
      decode d.H (offset d (p % b)) (d.m p) i = d.input p i := by
    obtain ⟨hip,hr,hq⟩ := he i (union_subset_union sdiff_subset sdiff_subset hi)
    exact (input_regular hp hip hr hq (hcop i hi) hb hpb (hdiv i hi)).symm
  constructor
  · intro i hi
    by_cases h : i ∈ U
    · simp [readPoint,replace,refresh,record,extend,h]
    · simpa only [readPoint,replace,refresh,record,ite_eq_right h] using
        hreg i (mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
  · intro i hi
    by_cases h : i ∈ V
    · simp [readPoint,replace,refresh,record,extend,h]
    · simpa only [readPoint,replace,refresh,record,ite_eq_right h] using
        hreg i (mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩))

theorem record_congr (hp : p ∈ d.P) {p' : ℕ} (hp' : p' ∈ d.P)
    (hunit : d.H.Coprime (d.m p).natAbs) (ha : rad (U ∪ V) ∣ d.H) (hb : b.Coprime d.H)
    (hel : d.Eligible (U ∪ V)) (heq : record d U V b p = record d U V b p') :
    d.m p = d.m p' ∧ p ≡ p' [MOD d.H * rad (U ∪ V) * b] := by
  have he : d.m p = d.m p' := congrArg (fun x => x.1.2) heq
  refine ⟨he, fibre_congr hp hp' hunit he ha hb hel ?_ (congrArg (fun x => x.1.1) heq)⟩
  intro i hi
  rcases mem_union.mp hi with hi | hi
  · exact congrArg (fun x => x.2.1 ⟨i,hi⟩) heq
  · exact congrArg (fun x => x.2.2 ⟨i,hi⟩) heq

theorem domination (hf : Fibres d z l r A)
    (hm : ∀ p ∈ d.P, d.m p ∈ intervalUnits d.H l r)
    (ha : rad (U ∪ V) ∣ d.H) (hb : b.Coprime d.H) (hb₀ : 0 < b)
    (hpb : ∀ p ∈ d.P, p.Coprime b)
    (hel : d.Eligible (U ∪ V)) (hdis : Disjoint U V)
    (hsize : (rad (U ∪ V):ℝ) * b ≤ LargeModulus.scale z ^ 2)
    (hX : 0 ≤ weight d.H (r-l)) (G : Classes → Prop) (g : ℕ → Prop)
    (hG : ∀ p ∈ d.P, g p → G (readPoint d U V (record d U V b p))) :
    ((d.P.filter g).card:ℝ) / d.n ≤
      A * (model d U V b (intervalUnits d.H l r) hX).prob G := by
  let R := (patterns U V b (intervalUnits d.H l r)).filter fun x => G (readPoint d U V x)
  let F := fun x => d.P.filter fun p => record d U V b p = x
  let L := A * weight d.H (r-l) / ((rad (U ∪ V):ℝ)*b.totient)
  have hsub : d.P.filter g ⊆ R.biUnion F := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨record_mem hp hb₀ (hpb p hp) hel (hm p hp),
      hG p hp h⟩,mem_filter.mpr ⟨hp,rfl⟩⟩
  have hcard : ∀ x ∈ R, ((F x).card:ℝ) / d.n ≤ L := by
    intro x _
    refine hf _ _ (rad_pos (fun i hi => (hel i hi).1)) hb₀ ha hb hsize (F x)
      (filter_subset _ _) ?_
    intro p hp p' hp'
    obtain ⟨hp,hr⟩ := mem_filter.mp hp
    obtain ⟨hp',hr'⟩ := mem_filter.mp hp'
    exact record_congr hp hp' (mem_intervalUnits.mp (hm p hp)).2 ha hb hel (hr.trans hr'.symm)
  calc
    _ ≤ ((∑ x ∈ R, (F x).card : ℕ):ℝ) / d.n :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)) d.n_pos.le
    _ = ∑ x ∈ R, ((F x).card:ℝ)/d.n := by
      rw [Nat.cast_sum, div_eq_mul_inv,sum_mul]; simp only [div_eq_mul_inv]
    _ ≤ ∑ _ ∈ R, L := sum_le_sum hcard
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,model_prob d hdis]
      unfold L R
      ring

theorem model_bound (hf : Fibres d z l r A) (hh : 0 < d.H)
    (hm : ∀ p ∈ d.P, d.m p ∈ intervalUnits d.H l r)
    (hel : d.Eligible (B ∪ P)) (hdis : Disjoint B P)
    (hsize : modulusProd (B ∪ P) ≤ LargeModulus.scale z ^ 2)
    (hX : 0 ≤ weight d.H (r-l)) (G : Classes → Prop) (g : ℕ → Prop)
    (hG : ∀ p ∈ d.P, g p → ∀ x : Classes, (∀ i ∈ B, x.1 i = d.input p i) →
      (∀ i ∈ P, x.2 i = d.input p i) → G x) :
    ∃ b : ℕ, 0 < b ∧ ((d.P.filter g).card:ℝ) / d.n ≤ A *
      (model d (singular d.H B) (singular d.H P) b (intervalUnits d.H l r) hX).prob G := by
  let U := singular d.H B
  let V := singular d.H P
  let T := B \ U ∪ (P \ V)
  let b := rad T
  have hsub : U ∪ V ⊆ B ∪ P := union_subset_union (singular_sub _ _) (singular_sub _ _)
  have hsub' : T ⊆ B ∪ P := union_subset_union sdiff_subset sdiff_subset
  have h₀ : d.Eligible (U ∪ V) := fun i hi => hel i (hsub hi)
  have h₁ : d.Eligible T := fun i hi => hel i (hsub' hi)
  have ha : rad (U ∪ V) ∣ d.H := by
    refine rad_dvd hh (fun i hi => (h₀ i hi).1) ?_
    intro i hi
    rcases mem_union.mp hi with hi | hi <;> exact (mem_filter.mp hi).2
  have hcop (i) (hi : i ∈ T) : d.H.Coprime i := by
    rcases mem_union.mp hi with h | h
    · exact regular_coprime (fun i hi => (hel i (mem_union_left _ hi)).1) h
    · exact regular_coprime (fun i hi => (hel i (mem_union_right _ hi)).1) h
  have hb₀ : 0 < b := rad_pos (fun i hi => (h₁ i hi).1)
  have hb : b.Coprime d.H := (Nat.coprime_prod_right_iff.mpr hcop).symm
  have hpb (p) (hp : p ∈ d.P) : p.Coprime b :=
    Nat.coprime_prod_right_iff.mpr fun i hi => bin_coprime hp (h₁ i hi).1 (h₁ i hi).2.1
  have hT : T = (B ∪ P) \ (U ∪ V) := by
    ext i
    simp only [T,U,V,singular,mem_union,mem_sdiff,mem_filter]
    tauto
  have hs : (rad (U ∪ V):ℝ)*b ≤ LargeModulus.scale z ^ 2 := by
    unfold b
    rw [cast_rad,cast_rad,hT,mul_comm,modulusProd,modulusProd,prod_sdiff hsub]
    exact hsize
  refine ⟨b,hb₀,domination hf hm ha hb hb₀ hpb h₀
    (Disjoint.mono (singular_sub _ _) (singular_sub _ _) hdis) hs hX G g ?_⟩
  intro p hp hg
  have he := read_record (B := B) (P := P) (U := U) (V := V) hp hb₀ (hpb p hp)
    hel (fun i hi => dvd_rad hi) hcop
  exact hG p hp hg _ he.1 he.2

end SmallModulus

end PrimeCover.Sampling
