/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.NullModelCounts

@[expose] public section

/-! # Patterns for the large-modulus transfer

Exact, finite version of the change of coordinates in §6 of the log-powers
paper. The moduli may include both a fixed pin and every sampled prime.
The inverse change of variables does not divide by H on its bad factors.
-/
noncomputable section
open Finset
namespace PrimeCover.LargeModulus

abbrev Rows (a b : ℕ) := (ZMod a)ˣ × (ZMod b)ˣ
abbrev Hits (a b : ℕ) := ZMod a × ZMod b
abbrev Pattern (a b : ℕ) := Rows a b × Hits a b

variable {a b H p : ℕ} {C : ℤ}

theorem coordinates (hp : p.Prime) (h : ¬p ∣ H) (C : ℤ) :
    ∃ (k : ℕ) (m : ℤ), k < p ∧ (p : ℤ) * m = C + (H : ℤ) * k := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let u := ZMod.unitOfCoprime H (hp.coprime_iff_not_dvd.mpr h).symm
  let x := (↑u⁻¹ : ZMod p) * (- (C : ZMod p))
  have hd : (p : ℤ) ∣ C + (H : ℤ) * (x.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    change (C : ZMod p) + (↑u : ZMod p) * ((↑u⁻¹ : ZMod p) * _) = _
    rw [← mul_assoc, Units.mul_inv, one_mul, add_neg_cancel]
  obtain ⟨m, hm⟩ := hd
  exact ⟨x.val, m, x.val_lt, hm.symm⟩

def row (p n : ℕ) : (ZMod n)ˣ :=
  if h : p.Coprime n then ZMod.unitOfCoprime p h else 1

theorem coe_row (h : p.Coprime a) : (row p a : ZMod a) = p := by
  rw [row, dite_eq_left h, ZMod.coe_unitOfCoprime]

def pattern (a b : ℕ) (k : ℕ → ℕ) (m : ℕ → ℤ) (p : ℕ) : Pattern a b :=
  ((row p a, row p b), (k p, m p))

/-- Solve k + pj = u and m + Hj = v(p) in the two coprime parts.
For each prescribed pair of unit rows this is a permutation, including
when either modulus equals one. -/
def offsets (u : ZMod a) (v : (ZMod b)ˣ → ZMod b) (h : (ZMod b)ˣ)
    (r : Rows a b) : Equiv.Perm (Hits a b) :=
  ((Equiv.subLeft u).trans r.1⁻¹.mulLeft).prodCongr
    ((Equiv.subLeft (v r.2)).trans h⁻¹.mulLeft)

theorem offsets_iff (u : ZMod a) (v : (ZMod b)ˣ → ZMod b) (h : (ZMod b)ˣ)
    (r : Rows a b) (x j : Hits a b) :
    j = offsets u v h r x ↔
      x.1 + (r.1 : ZMod a) * j.1 = u ∧ x.2 + (h : ZMod b) * j.2 = v r.2 := by
  have aux {n : ℕ} (e : (ZMod n)ˣ) (s y t : ZMod n) :
      y = (↑e⁻¹ : ZMod n) * (t - s) ↔ s + (e : ZMod n) * y = t := by
    constructor
    · rintro rfl
      rw [← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel]
    · intro he
      rw [← he, add_sub_cancel_left, ← mul_assoc, Units.inv_mul, one_mul]
  rw [Prod.ext_iff]
  exact and_congr (aux r.1 x.1 j.1 u) (aux h x.2 j.2 (v r.2))

theorem prescribed_hits (hH : H.Coprime b) (hp : p.Coprime a)
    (u : ZMod a) (v : (ZMod b)ˣ → ZMod b) (k : ℕ → ℕ) (m : ℕ → ℤ) (j : ℕ) :
    ((j : ZMod a), (j : ZMod b)) =
      offsets u v (ZMod.unitOfCoprime H hH) (pattern a b k m p).1 (pattern a b k m p).2 ↔
    (k p : ZMod a) + (p : ZMod a) * j = u ∧
    (m p : ZMod b) + (H : ZMod b) * j = v (row p b) := by
  rw [offsets_iff]
  simp only [pattern, coe_row hp, ZMod.coe_unitOfCoprime]

variable [NeZero a] [NeZero b]

theorem card_pattern (a b : ℕ) [NeZero a] [NeZero b] :
    Fintype.card (Pattern a b) = a * a.totient * b * b.totient := by
  simp only [Pattern, Rows, Hits, Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card]
  ac_rfl

/-- A uniform pattern induces a uniform pair of hit classes. -/
theorem event_fraction {X : Type} [DecidableEq X] [Fintype X] [Nonempty X]
    (f : Rows a b → Hits a b ≃ X) (D : Finset X) :
    ((univ.filter (fun r : Pattern a b => f r.1 r.2 ∈ D)).card : ℝ) /
        (Fintype.card (Pattern a b) : ℝ) =
      (D.card : ℝ) / (Fintype.card X : ℝ) := by
  classical
  have hs (r : Rows a b) :
      (∑ x : Hits a b, if f r x ∈ D then (1 : ℝ) else 0) = D.card := by
    rw [Equiv.sum_comp (f r) (fun x => if x ∈ D then (1 : ℝ) else 0)]
    rw [← sum_filter]
    simp
  rw [← sum_boole, Fintype.sum_prod_type]
  simp_rw [hs]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod (Rows a b) (Hits a b),
    Fintype.card_congr (f (1,1)), Nat.cast_mul]
  exact mul_div_mul_left _ _ (by positivity)


/-- The CRT with coordinates indexed by the actual test primes. -/
def residues (T : Finset ℕ) (x : ZMod (∏ i ∈ T, i)) : (i : T) → ZMod i.val :=
  fun _ => x.val

theorem residues_bijective {T : Finset ℕ} (hp : ∀ i ∈ T, i.Prime)
    [∀ i : T, NeZero i.val] : Function.Bijective (residues T) := by
  have hT : 0 < ∏ i ∈ T, i := prod_pos fun i hi => (hp i hi).pos
  let _ : NeZero (∏ i ∈ T, i) := ⟨hT.ne'⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro x y h
    have hc : x.val ≡ y.val [MOD ∏ i ∈ T, i] := by
      apply Sampling.NullModel.modEq_prod hp
      intro i hi
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrFun h ⟨i, hi⟩)
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
  · rw [ZMod.card, Fintype.card_pi]
    simp_rw [ZMod.card]
    exact (prod_attach T id).symm

def hitEquiv {T : Finset ℕ} (hp : ∀ i ∈ T, i.Prime) [∀ i : T, NeZero i.val]
    (hc : a.Coprime b) (he : a * b = ∏ i ∈ T, i) :
    Hits a b ≃ ((i : T) → ZMod i.val) :=
  ((ZMod.chineseRemainder hc).symm.toEquiv.trans
    (Equiv.cast (congrArg ZMod he))).trans
    (Equiv.ofBijective _ (residues_bijective hp))

omit [NeZero a] [NeZero b] in
theorem hitEquiv_nat {T : Finset ℕ} (hp : ∀ i ∈ T, i.Prime) [∀ i : T, NeZero i.val]
    (hc : a.Coprime b) (he : a * b = ∏ i ∈ T, i) (j : ℕ) (i : T) :
    hitEquiv hp hc he (j, j) i = (j : ZMod i.val) := by
  have hd : i.val ∣ (∏ t ∈ T, t) := dvd_prod_of_mem id i.property
  have hcast (x y : ℕ) (h : x = y) :
      Equiv.cast (congrArg ZMod h) (j : ZMod x) = (j : ZMod y) := by
    subst y
    rfl
  have hj : (ZMod.chineseRemainder hc).symm ((j : ZMod a), (j : ZMod b)) =
      (j : ZMod (a * b)) := by
    rw [RingEquiv.symm_apply_eq, map_natCast]
    rfl
  change ((Equiv.cast (congrArg ZMod he) ((ZMod.chineseRemainder hc).symm _)).val :
    ZMod i.val) = _
  rw [hj, hcast _ _ he, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq _ _).of_dvd hd

end PrimeCover.LargeModulus
