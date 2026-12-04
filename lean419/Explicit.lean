import LogGain

/-! Explicit paper exponent from the three numerical estimates, for the
same unrestricted residue assignments and the natural supremum Y. -/
namespace LogGain.Explicit
open Filter Asymptotics

private noncomputable abbrev κ : ℝ := 1/64

/-- The eventual survivor coefficient obtained from the reference margin. -/
def Core : Prop := ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
  (313/10000 : ℝ) * Real.log (Real.log z) * ((lengthAt z : ℝ) / (Real.log z)^2)
  ≤ (survivors ⌊z⌋₊ (lengthAt z) a).card

/-- Banks–Ford–Tao progression estimate with room above its coefficient two. -/
def ClassCap : Prop := ∀ᶠ z : ℝ in atTop, ∀ (x : ℕ), (x : ℝ) ≤ z*(Real.log z)^κ →
  ∀ (a : ℕ → ℕ) (p : ℕ), p ∈ band z x →
    ((hits (survivors ⌊z⌋₊ (lengthAt z) a) a p).card : ℝ)
      ≤ ((2001/1000 : ℝ) * ((lengthAt z : ℝ) / Real.log z)) * (p : ℝ)⁻¹

/-- PNT and partial summation give leading coefficient 1/64 for this band. -/
def ReciprocalSum : Prop := ∀ᶠ z : ℝ in atTop, ∀ (x : ℕ),
  z ≤ x → (x : ℝ) ≤ z*(Real.log z)^κ →
    (∑ p ∈ band z x, (p : ℝ)⁻¹) ≤ (2001/128000 : ℝ) * Real.log (Real.log z) / Real.log z

theorem explicit_log_gain (hcore : Core) (hcap : ClassCap) (hsum : ReciprocalSum) :
    (fun x : ℕ => (Y x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ)^2 / (Real.log (x : ℝ))^(2+(1/32 : ℝ))) := by
  classical
  rw [show (1/32 : ℝ) = 2*κ by norm_num [κ]]
  apply bound_of_protected_band (by norm_num [κ]) (by norm_num [κ])
  filter_upwards [hcore,hcap,hsum,eventually_gt_atTop (Real.exp 1)] with z hb hc hs hz
  have hzpos := (Real.exp_pos 1).trans hz
  have hL : 1 < Real.log z := by simpa using Real.log_lt_log (Real.exp_pos 1) hz
  have hLpos : 0 < Real.log z := by linarith
  have hLL := Real.log_pos hL
  have hfloor : 1 ≤ lengthAt z := by
    apply Nat.le_floor
    apply (le_div_iff₀ (sq_pos_of_pos hLpos)).mpr
    simp only [Nat.cast_one, one_mul]
    exact pow_le_pow_left₀ hLpos.le (Real.log_le_self hzpos.le) 2
  intro x hzx hx
  have hy := Y_le_of_survivors (x := x) (l := lengthAt z) (by
    intro a
    let s := survivors ⌊z⌋₊ (lengthAt z) a
    let t := survivors x (lengthAt z) a
    change t.Nonempty
    by_contra hempty
    have ht := Finset.not_nonempty_iff_eq_empty.mp hempty
    have hincl : s \ t ⊆ (band z x).biUnion (hits s a) := removed_subset z x a
    rw [ht, Finset.sdiff_empty] at hincl
    have hint : s.card ≤ ∑ p ∈ band z x, (hits s a p).card :=
      (Finset.card_le_card hincl).trans Finset.card_biUnion_le
    have hreal : (s.card : ℝ) ≤ ∑ p ∈ band z x, ((hits s a p).card : ℝ) := by
      exact_mod_cast hint
    let A := (2001/1000 : ℝ) * ((lengthAt z : ℝ) / Real.log z)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hup : (s.card : ℝ) ≤ A * ((2001/128000 : ℝ)*Real.log (Real.log z)/Real.log z) := by
      calc (s.card : ℝ) ≤ ∑ p ∈ band z x, ((hits s a p).card : ℝ) := hreal
        _ ≤ ∑ p ∈ band z x, A * (p : ℝ)⁻¹ := Finset.sum_le_sum (hc x hx a)
        _ = A * ∑ p ∈ band z x, (p : ℝ)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hs x hzx hx) hA
    have hscale : 0 < Real.log (Real.log z) * ((lengthAt z : ℝ) / (Real.log z)^2) := by positivity
    have hlt := mul_lt_mul_of_pos_right
      (by norm_num : (2001/1000 : ℝ)*(2001/128000) < 313/10000) hscale
    have hlo := hb a
    change _ ≤ (s.card : ℝ) at hlo
    dsimp only [A] at hup
    ring_nf at hup hlo hlt
    linarith)
  exact (by exact_mod_cast hy : (Y x : ℝ) ≤ lengthAt z).trans
    (Nat.floor_le (by positivity : 0 ≤ z^2/(Real.log z)^2))

#print axioms explicit_log_gain
end LogGain.Explicit
