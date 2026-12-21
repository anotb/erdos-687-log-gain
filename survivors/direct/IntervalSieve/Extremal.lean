module

public import IntervalSieve.Targets
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The interval sieve minimum of Banks, Ford and Tao

This is the deterministic extremum of *Large prime gaps and probabilistic
models*, (1.9) and (1.11). The limit improves the lower bound in (1.12),
as asked in §1.7(1), provided the uniform survivor theorem holds.
-/

noncomputable section
open Filter Finset
open scoped Classical
namespace BanksFordTao

/-- For y ≥ 2, the positions in the closed interval [0,y] avoiding the
one residue a p modulo each prime p ≤ √(y / log y). The natural number a p
represents a residue class, so all choices are allowed. -/
def sifted (y : ℝ) (a : ℕ → ℕ) : Finset ℕ :=
  (Icc 0 ⌊y⌋₊).filter fun n =>
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.sqrt (y / Real.log y) → ¬ n ≡ a p [MOD p]

/-- The minimum number of survivors over all choices of the residues. -/
def W (y : ℝ) : ℕ :=
  sInf (Set.range fun a : ℕ → ℕ => (sifted y a).card)

theorem W_attained (y : ℝ) : ∃ a : ℕ → ℕ, (sifted y a).card = W y :=
  Nat.sInf_mem (s := Set.range fun a : ℕ → ℕ => (sifted y a).card) (Set.range_nonempty _)

theorem W_le (y : ℝ) (a : ℕ → ℕ) : W y ≤ (sifted y a).card :=
  Nat.sInf_le (s := Set.range fun f : ℕ → ℕ => (sifted y f).card) ⟨a, rfl⟩

open PrimeCover PrimeCover.IntervalSieve

/-- Dropping zero and sieving up to √⌊y⌋ can only decrease the count. -/
private theorem subset_sifted {y : ℝ} (hy : y / Real.log y ≤ (⌊y⌋₊ : ℝ)) (a : ℕ → ℕ) :
    survivors ⌊Real.sqrt (⌊y⌋₊ : ℝ)⌋₊ ⌊y⌋₊ a ⊆ sifted y a := by
  intro m hm
  obtain ⟨hi, ha⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hi).2⟩, ?_⟩
  intro p hp hcut
  have hle := Nat.le_floor (hcut.trans (Real.sqrt_le_sqrt hy))
  exact ha p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hle⟩, hp⟩)

/-- The rounding costs at most a factor four for large real y. -/
private theorem floor_bounds {y n : ℝ} (hn : 2 ≤ n) (hny : n ≤ y)
    (hy : y ≤ 2 * n) (hl : 2 ≤ Real.log n) :
    y / Real.log y ≤ n ∧ y * core y ≤ 4 * n * core n := by
  have hn₀ : 0 < n := by linarith
  have hy₀ := hn₀.trans_le hny
  have hl₀ : 0 < Real.log n := by linarith
  have hc := Real.log_le_log hn₀ hny
  have hly := hl₀.trans_le hc
  constructor
  · rw [div_le_iff₀ hly]
    exact hy.trans (by rw [mul_comm n]; exact mul_le_mul_of_nonneg_right (hl.trans hc) hn₀.le)
  have h₁ : Real.log y ≤ 2 * Real.log n := by
    have he : y ≤ n^2 := hy.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hn hn₀.le)
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hy₀ he
  have h₂ : Real.log (Real.log y) ≤ 2 * Real.log (Real.log n) := by
    have he : Real.log y ≤ (Real.log n)^2 :=
      h₁.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hl hl₀.le)
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hly he
  have h₃ := Real.log_nonneg (show 1 ≤ Real.log n by linarith)
  have hcore : core y ≤ 2 * core n := by
    rw [core, core, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_right h₂ (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hl₀.le hc 2))
  have hpos : 0 ≤ core n := div_nonneg h₃ (sq_nonneg _)
  calc
    _ ≤ y * (2 * core n) := mul_le_mul_of_nonneg_left hcore hy₀.le
    _ ≤ (2 * n) * (2 * core n) := mul_le_mul_of_nonneg_right hy (by positivity)
    _ = _ := by ring

private theorem W_lower (hs : StrongSurvival) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ y : ℝ in atTop, C * y * core y ≤ (W y : ℝ) := by
  have hf := tendsto_nat_floor_atTop (α := ℝ)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hf
  filter_upwards [eventually_ge_atTop (0 : ℝ), hn.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 2),
    hf.eventually (hs 0 (4 * C) (by positivity))] with y hy₀ hfloor hlog hsurv
  change 2 ≤ (⌊y⌋₊ : ℝ) at hfloor
  have hy : y ≤ 2 * (⌊y⌋₊ : ℝ) := by linarith only [hfloor, Nat.lt_floor_add_one y]
  obtain ⟨hcut, hcore⟩ := floor_bounds hfloor (Nat.floor_le hy₀) hy hlog
  obtain ⟨a, ha⟩ := W_attained y
  have h := hsurv a
  rw [pow_zero, mul_one] at h
  rw [← ha]
  calc
    _ = C * (y * core y) := mul_assoc _ _ _
    _ ≤ C * (4 * (⌊y⌋₊ : ℝ) * core ⌊y⌋₊) := mul_le_mul_of_nonneg_left hcore hC.le
    _ = 4 * C * (⌊y⌋₊ : ℝ) * core ⌊y⌋₊ := by ring
    _ ≤ _ := h.trans (Nat.cast_le.mpr (card_le_card (subset_sifted hcut a)))

/-- The coefficient of y log log y / (log y)² tends to infinity, for real y. -/
theorem tendsto_W_of_strong (hs : StrongSurvival) :
    Tendsto (fun y : ℝ => (W y : ℝ) * (Real.log y)^2 / (y * Real.log (Real.log y)))
      atTop atTop := by
  refine tendsto_atTop.2 fun C => ?_
  have hC : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [W_lower hs _ hC, eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1)] with y h hy hl
  have hl₀ := zero_lt_one.trans hl
  have hll := Real.log_pos hl
  rw [core, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_assoc] at h
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)).trans h

/-- The same divergence for integer lengths, still including positions 0 and y. -/
theorem tendsto_W_nat_of_strong (hs : StrongSurvival) :
    Tendsto (fun y : ℕ => (W y : ℝ) * (Real.log y)^2 / ((y : ℝ) * Real.log (Real.log y)))
      atTop atTop :=
  (tendsto_W_of_strong hs).comp tendsto_natCast_atTop_atTop

end BanksFordTao
