/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.LargeModulusPatterns

@[expose] public section

/-! # Counting patterns by sifted rectangles

The external analytic input is a bound for integer pairs in a *single*
sifted rectangle with prescribed congruences, of the form proved in
OpenAI, Jacobsthal, Estimates/SourceLargePairBound.lean.  Here the horizontal
bin is subdivided into equally spaced closed pieces, with possible overlap
on endpoints.  The signed numerator is arbitrary.
-/
noncomputable section
open Finset
namespace PrimeCover.LargeModulus

variable {a b H K : ℕ} {C : ℤ} {P L : Finset ℕ} {R W A : ℝ}

def cell (H a b : ℕ) (C k₀ p₀ p₁ m₁ : ℤ) (L : Finset ℕ)
    (x x' y y' : ℝ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Icc ⌈x⌉ ⌊x'⌋ : Finset ℤ) ×ˢ (Icc ⌈y⌉ ⌊y'⌋ : Finset ℤ)).filter
    fun t => Int.ModEq a t.1 p₀ ∧ Int.ModEq b t.1 p₁ ∧ Int.ModEq b t.2 m₁ ∧
      Int.ModEq ((H * a : ℕ) : ℤ) (t.1 * t.2) (C + H * k₀) ∧
      ∀ l ∈ L, ¬(l : ℤ) ∣ t.1

/-- The sieve estimate is local in both coordinates. No reference here
to an event, the bin's population, or a distribution on the samples. -/
def RectangleBound (H a b : ℕ) (C : ℤ) (L : Finset ℕ) (R A : ℝ) : Prop :=
  ∀ k₀ p₀ p₁ m₁ : ℤ, Int.gcd p₀ a = 1 → Int.gcd p₁ b = 1 →
  ∀ x x' y y' : ℝ, x ≤ x' → x' - x ≤ R → y ≤ y' → y' - y ≤ 2 * H →
    ((cell H a b C k₀ p₀ p₁ m₁ L x x' y y').card : ℝ) ≤
      A * (x' - x) / (((a * a.totient * b * b.totient : ℕ) : ℝ) * Real.log R) +
        R ^ (9 / 10 : ℝ)

theorem piece_exists (hK : 0 < K) {p : ℝ} (hp : R ≤ p)
    (hm : p ≤ R + (K : ℝ) * W) :
    ∃ i ∈ range K, R + (i : ℝ) * W ≤ p ∧ p ≤ R + (i : ℝ) * W + W := by
  induction K with
  | zero => omega
  | succ n ih =>
    by_cases hh : R + (n : ℝ) * W ≤ p
    · refine ⟨n, mem_range.mpr (Nat.lt_succ_self _), hh, ?_⟩
      push_cast at hm
      linarith
    · have hn : 0 < n := Nat.pos_of_ne_zero fun hz => by subst n; simp [hp] at hh
      obtain ⟨i, hi, hl, hr⟩ := ih hn (le_of_not_ge hh)
      exact ⟨i, mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)), hl, hr⟩

theorem vertical {x p c h w m k : ℝ} (hR : 0 < R) (hx : R ≤ x) (hxp : x ≤ p)
    (hp : p ≤ x + w) (hh : 0 ≤ h) (hsize : 2 * |c| * w ≤ h * R ^ 2)
    (hk : 0 ≤ k) (hkp : k ≤ p) (he : p * m = c + h * k) :
    c / x - h / 2 ≤ m ∧ m ≤ c / x - h / 2 + 2 * h := by
  have hx' := hR.trans_le hx
  have hp' := hx'.trans_le hxp
  have hvar : |c / x - c / p| ≤ h / 2 := by
    rw [show c / x - c / p = c * (p - x) / (x * p) by field_simp,
      abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxp), abs_of_pos (mul_pos hx' hp'),
      div_le_iff₀ (mul_pos hx' hp')]
    have hb : R ^ 2 ≤ x * p := by
      rw [sq]
      exact mul_le_mul hx (hx.trans hxp) hR.le hx'.le
    linarith [mul_le_mul_of_nonneg_left (show p - x ≤ w by linarith) (abs_nonneg c),
      mul_le_mul_of_nonneg_left hb hh]
  have hl : c / p ≤ m := (div_le_iff₀ hp').mpr (by nlinarith [mul_nonneg hh hk])
  have hu : m - h ≤ c / p := (le_div_iff₀ hp').mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hkp hh])
  rw [abs_le] at hvar
  constructor <;> linarith

variable [NeZero a] [NeZero b]

theorem one_piece (hs : RectangleBound H a b C L R A) (hR : 0 < R)
    (hL : ∀ l ∈ L, l.Prime ∧ (l : ℝ) ≤ R)
    (hP : ∀ p ∈ P, p.Prime ∧ R < (p : ℝ) ∧ p.Coprime a ∧ p.Coprime b)
    (k : ℕ → ℕ) (m : ℕ → ℤ)
    (hk : ∀ p ∈ P, k p < p ∧ (p : ℤ) * m p = C + H * (k p : ℤ))
    (hW : 0 ≤ W) (hWR : W ≤ R) (hsize : 2 * |(C : ℝ)| * W ≤ H * R ^ 2)
    (d : Pattern a b) (x : ℝ) (hx : R ≤ x)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p ∈ P ∧ pattern a b k m p = d ∧
      x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x + W) :
    (Q.card : ℝ) ≤ A * W / ((Fintype.card (Pattern a b) : ℝ) * Real.log R) +
      R ^ (9 / 10 : ℝ) := by
  let y := (C : ℝ) / x - (H : ℝ) / 2
  let u := (d.1.1 : ZMod a).val
  let v := (d.1.2 : ZMod b).val
  have hu : Int.gcd (u : ℤ) (a : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact ZMod.val_coe_unit_coprime d.1.1
  have hv : Int.gcd (v : ℤ) (b : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact ZMod.val_coe_unit_coprime d.1.2
  have hb := hs d.2.1.val u v d.2.2.val hu hv x (x + W) y (y + 2 * H)
    (by linarith) (by linarith) (by simp) (by linarith)
  rw [add_sub_cancel_left, ← card_pattern] at hb
  apply le_trans _ hb
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun p => ((p : ℤ), m p)) ?_
    (fun _ _ _ _ h => Int.ofNat_inj.mp (congrArg Prod.fst h))
  intro p hp
  obtain ⟨hp', hd, hxp, hpp⟩ := hQ p hp
  obtain ⟨hprime, hRp, hpa, hpb⟩ := hP p hp'
  obtain ⟨hkp, he⟩ := hk p hp'
  have he' : (p : ℝ) * (m p : ℝ) = (C : ℝ) + (H : ℝ) * (k p : ℝ) := by
    exact_mod_cast he
  have hy := vertical hR hx hxp hpp (Nat.cast_nonneg H) hsize (Nat.cast_nonneg _)
    (Nat.cast_le.mpr hkp.le) he'
  subst d
  simp only [cell, mem_coe, mem_filter, mem_product, mem_Icc, Int.ceil_le, Int.le_floor,
    Int.cast_natCast]
  refine ⟨⟨⟨hxp,hpp⟩,hy⟩,?_,?_,?_,?_,?_⟩
  · rw [← ZMod.intCast_eq_intCast_iff]
    simp [u, pattern, coe_row hpa]
  · rw [← ZMod.intCast_eq_intCast_iff]
    simp [v, pattern, coe_row hpb]
  · rw [← ZMod.intCast_eq_intCast_iff]
    simp [pattern]
  · rw [he, Nat.cast_mul]
    apply Int.ModEq.add_left
    apply Int.ModEq.mul_left'
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [pattern]
  · intro l hl hd
    obtain ⟨hlp, hle⟩ := hL l hl
    have hd' : l ∣ p := by exact_mod_cast hd
    have : l = p := (Nat.prime_dvd_prime_iff_eq hlp hprime).mp hd'
    exact (ne_of_lt (hle.trans_lt hRp)) (congrArg Nat.cast this)


theorem count_pattern (hs : RectangleBound H a b C L R A) (hR : 0 < R)
    (hL : ∀ l ∈ L, l.Prime ∧ (l : ℝ) ≤ R)
    (hP : ∀ p ∈ P, p.Prime ∧ R < (p : ℝ) ∧ p.Coprime a ∧ p.Coprime b)
    (k : ℕ → ℕ) (m : ℕ → ℤ)
    (hk : ∀ p ∈ P, k p < p ∧ (p : ℤ) * m p = C + H * (k p : ℤ))
    (hW : 0 ≤ W) (hWR : W ≤ R) (hsize : 2 * |(C : ℝ)| * W ≤ H * R ^ 2)
    (hK : 0 < K) (hcover : ∀ p ∈ P, (p : ℝ) ≤ R + K * W) (d : Pattern a b) :
    ((P.filter (fun p => pattern a b k m p = d)).card : ℝ) ≤
      K * (A * W / ((Fintype.card (Pattern a b) : ℝ) * Real.log R) +
        R ^ (9 / 10 : ℝ)) := by
  let Q := fun i : ℕ => P.filter (fun p => pattern a b k m p = d ∧
    R + i * W ≤ (p : ℝ) ∧ (p : ℝ) ≤ R + i * W + W)
  have hsub : P.filter (fun p => pattern a b k m p = d) ⊆ (range K).biUnion Q := by
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    obtain ⟨i, hi, hl, hr⟩ := piece_exists hK (hP p hp).2.1.le (hcover p hp)
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hp, hd, hl, hr⟩⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  have hbound (i : ℕ) (_ : i ∈ range K) :=
    one_piece hs hR hL hP k m hk hW hWR hsize d (R + i * W)
      (le_add_of_nonneg_right (by positivity)) (Q i) (fun _ hp => mem_filter.mp hp)
  simpa only [sum_const, nsmul_eq_mul, card_range] using sum_le_sum hbound

/-- Equation (transfer-major), with its exact population and error.
Here P can already omit the primes dividing H. The denominator n is the
size of the full bin. A single K suffices for every valid sample. -/
theorem transfer_major {n ξ : ℝ} (hs : RectangleBound H a b C L R A)
    (hR : 1 < R) (hA : 0 ≤ A) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hn : ξ * R / (16 * Real.log R) ≤ n)
    (hL : ∀ l ∈ L, l.Prime ∧ (l : ℝ) ≤ R)
    (hP : ∀ p ∈ P, p.Prime ∧ R < (p : ℝ) ∧ p.Coprime a ∧ p.Coprime b)
    (hcover : ∀ p ∈ P, (p : ℝ) ≤ R + ξ * R)
    (k : ℕ → ℕ) (m : ℕ → ℤ)
    (hk : ∀ p ∈ P, k p < p ∧ (p : ℤ) * m p = C + H * (k p : ℤ))
    (hK : 0 < K) (hsize : 2 * |(C : ℝ)| ≤ H * R * K)
    (D : Finset (Pattern a b)) :
    ((P.filter (fun p => pattern a b k m p ∈ D)).card : ℝ) / n ≤
      16 * A * ((D.card : ℝ) / Fintype.card (Pattern a b)) +
      Fintype.card (Pattern a b) * (K : ℝ) * R ^ (9 / 10 : ℝ) / n := by
  let W := ξ * R / K
  have hR' := zero_lt_one.trans hR
  have hlog := Real.log_pos hR
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have he : (K : ℝ) * W = ξ * R := mul_div_cancel₀ _ hK'.ne'
  have hW : 0 ≤ W := by unfold W; positivity
  have hWR : W ≤ R := by
    have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith [mul_le_mul_of_nonneg_right hξ' hR'.le, mul_le_mul_of_nonneg_right hk1 hW]
  have hs' : 2 * |(C : ℝ)| * W ≤ H * R ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hsize hW).trans ?_
    rw [mul_assoc ((H : ℝ) * R), he]
    nlinarith only [mul_le_mul_of_nonneg_right hξ' (show 0 ≤ (H : ℝ) * R ^ 2 by positivity)]
  have hc (d : Pattern a b) (_ : d ∈ D) :=
    count_pattern hs hR' hL hP k m hk hW hWR hs' hK
      (fun p hp => by rw [he]; exact hcover p hp) d
  have hb := sum_le_sum hc
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, sum_const, nsmul_eq_mul] at hb
  refine (div_le_div_of_nonneg_right hb hn'.le).trans ?_
  rw [mul_add, mul_add, add_div]
  apply add_le_add
  · have hM : 0 < (Fintype.card (Pattern a b) : ℝ) := by positivity
    have hpop := (div_le_iff₀ (show 0 < 16 * Real.log R by positivity)).mp hn
    rw [← he] at hpop
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hpop (show 0 ≤ (D.card : ℝ) * A by positivity)]
  · rw [← mul_assoc]
    gcongr
    exact card_le_univ _

end PrimeCover.LargeModulus
