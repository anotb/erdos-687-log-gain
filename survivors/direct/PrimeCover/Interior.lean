/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.InteriorSupport

@[expose] public section

/-! # The expansion error and the entry mass at every fixed counting exponent

We separate the occupation estimate at the reference length from the
individual progression estimate at the counting length. In particular,
the latter is invoked only when the actual spacing leaves length at least w.
-/
noncomputable section
open Filter
namespace PrimeCover.SieveTree.Interior

theorem tail_sum (ht : InputTail) (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℝ, ∀ᶠ z : ℝ in atTop, ∀ (f : ℕ → ℕ) (N : ℕ) (F : Finset Node),
      (∀ u ∈ F, Included f z N u ∧ L < residual z u) →
      (∑ u ∈ F, 1 / (u.path.prod : ℝ) * Real.exp (-(1 / 192) * residual z u)) ≤
        ε / B z ^ 2 := by
  obtain ⟨L, hl⟩ := ht ε he
  refine ⟨L, ?_⟩
  filter_upwards [hl, eventually_LargeAt 0] with z hz hlarge
  intro f N F hF
  have hB : 0 < B z := div_pos (Real.log_pos hlarge.one_lt) (Real.log_pos hlarge.one_lt_w)
  have h := hz (F.image fun u => u.path.reverse) (by
    intro ps hps
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hps
    exact (hF u hu).1.mem_prefixes hlarge) (by
    intro ps hps
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hps
    rw [wordGap_path]
    exact (hF u hu).2)
  have hi := paths_injective (F := F) (fun u hu => (hF u hu).1)
  rw [Finset.sum_image hi] at h
  simp only [wordGap_path, weight_eq, List.prod_reverse] at h
  rwa [le_div_iff₀ (sq_pos_of_pos hB), mul_comm]

/-- Entry mass follows from the exponential tail. The resulting constant is
allowed to depend on K. This estimate holds for every subfamily of entries. -/
theorem entry_mass (ht : InputTail) :
    ∀ᶠ K : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in atTop,
      ∀ (f : ℕ → ℕ) (N : ℕ) (F : Finset Node),
      (∀ u ∈ F, Included f z N u ∧ (K : ℝ) / 3 < residual z u ∧ residual z u ≤ K) →
      (∑ u ∈ F, 1 / (u.path.prod : ℝ)) ≤ C / B z ^ 2 := by
  obtain ⟨L, hl⟩ := tail_sum ht 1 zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3 * L))]
    with K hK
  refine ⟨Real.exp (K / 192 : ℝ), Real.exp_pos _, ?_⟩
  filter_upwards [hl] with z hz
  intro f N F hF
  have hsum := hz f N F fun u hu => ⟨(hF u hu).1, by linarith [(hF u hu).2.1]⟩
  calc
    _ ≤ Real.exp (K / 192 : ℝ) *
        ∑ u ∈ F, 1 / (u.path.prod : ℝ) * Real.exp (-(1 / 192) * residual z u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [mul_left_comm, ← Real.exp_add]
      exact le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp_iff.mpr (by linarith [(hF u hu).2.2]))
    _ ≤ _ := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hsum
        (Real.exp_pos (K / 192 : ℝ)).le

/-- Uniform relative errors away from short lengths. E_z ≤ a lets the entire
change of length enter the constant C, before the cutoff K is chosen. -/
theorem envelope (hs : InputSieve) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop, ∀ᶠ z : ℝ in atTop,
      ∀ (f : ℕ → ℕ) (u : Node), Included f z (lengthAt a z) u →
      (K : ℝ) / 3 < residual z u →
      |raw u - sieveMass a z u| ≤
        C * sieveMass a z u * Real.exp (-(1 / 192) * residual z u) := by
  obtain ⟨D, hD, hd⟩ := hs
  refine ⟨D * Real.exp (a / 192), mul_pos hD (Real.exp_pos _), ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (3 * (a + 1)))] with K hK
  filter_upwards [hd, eventually_LargeAt 0, eventually_shift_le a] with z hz hlarge hshift
  intro f u hu hr
  have hprod := (hu.safe hlarge).prod_pos
  let b := Real.log ((lengthAt a z : ℝ) / u.path.prod) / Real.log (w z)
  have hb : residual z u - b ≤ a :=
    (residual_shift hlarge.ref_pos hshift.1 hprod).trans_le hshift.2
  have hb' : 1 ≤ b := by linarith
  have h := hz (lengthAt a z) u.path.prod f hshift.1 hprod hu.squarefree
    (hu.large_factors hlarge) hb'
  have hm : 0 < sieveMass a z u :=
    div_pos (mul_pos (Nat.cast_pos.mpr hshift.1) (V₀_pos z)) (Nat.cast_pos.mpr hprod)
  have hm' : ((lengthAt a z : ℝ) / u.path.prod) * V₀ z = sieveMass a z u := by
    rw [sieveMass, mass, div_mul_eq_mul_div]
  rw [← hu.points_eq, hm'] at h
  change |raw u / sieveMass a z u - 1| ≤ D * Real.exp (-b / 192) at h
  have he : Real.exp (-b / 192) ≤ Real.exp (a / 192) * Real.exp (-(1 / 192) * residual z u) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  rw [div_sub_one hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm] at h
  refine h.trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hD.le) hm.le).trans_eq
    (by ring)

theorem raw_upper (hs : InputSieve) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop, ∀ᶠ z : ℝ in atTop,
      ∀ (f : ℕ → ℕ) (u : Node), Included f z (lengthAt a z) u →
      (K : ℝ) / 3 < residual z u → raw u ≤ C * sieveMass a z u := by
  obtain ⟨C, hc, h⟩ := envelope hs a
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [h] with K hk
  filter_upwards [hk] with z hz
  intro f u hu hr
  have he : Real.exp (-(1 / 192) * residual z u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) K])
  have hm : 0 ≤ sieveMass a z u :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (V₀_pos z).le) (Nat.cast_nonneg _)
  have h1 := (le_abs_self _).trans (hz f u hu hr)
  have h2 := mul_le_mul_of_nonneg_left he (mul_nonneg hc.le hm)
  linarith

/-- The interior error of every such cut costs at most one allotted budget.
No hypothesis is imposed on the earlier stopping decisions. -/
theorem interior_cost (hs : InputSieve) (ht : InputTail) (a c : ℝ) (hc : 0 < c) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ z : ℝ in atTop, ∀ (f : ℕ → ℕ) (stop : Node → Bool) (n : ℕ),
      (∀ u, Included f z (lengthAt a z) u → residual z u ≤ K → stop u = true) →
      cutSum f (admission z) stop (fun u => |raw u - sieveMass a z u|) 0 n
        (root f ⌊w z⌋₊ ⌊z⌋₊ (lengthAt a z)) ≤
        c * (lengthAt a z : ℝ) * V₀ z / B z ^ 2 := by
  obtain ⟨C, hC, henv⟩ := envelope hs a
  obtain ⟨L, hl⟩ := tail_sum ht (c / C) (div_pos hc hC)
  filter_upwards [henv, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop L)]
    with K hK hk
  filter_upwards [hK, hl] with z hZ hz
  intro f stop n hstop
  let F := captured f z stop false n (root f ⌊w z⌋₊ ⌊z⌋₊ (lengthAt a z))
  have hi : ∀ u ∈ F, Included f z (lengthAt a z) u :=
    fun _ hu => mem_captured_included Included.base hu
  have hgap : ∀ u ∈ F, (K : ℝ) < residual z u := by
    intro u hu
    by_contra! h
    have hfalse := mem_interior_not_stopped hu
    rw [hstop u (hi u hu) h] at hfalse
    contradiction
  have ht' := hz f (lengthAt a z) F fun u hu => ⟨hi u hu, hk.trans_lt (hgap u hu)⟩
  rw [cutSum_inside]
  let M := (lengthAt a z : ℝ) * V₀ z
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (V₀_pos z).le
  calc
    _ ≤ C * M * ∑ u ∈ F, 1 / (u.path.prod : ℝ) * Real.exp (-(1 / 192) * residual z u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hu' := hZ f u (hi u hu) (by linarith [hgap u hu, Nat.cast_nonneg (α := ℝ) K])
      exact hu'.trans_eq (by unfold sieveMass mass M; ring)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left ht' (mul_nonneg hC.le hm)).trans_eq ?_
      rw [← mul_div_assoc, mul_assoc C M, mul_left_comm C M, mul_div_cancel₀ _ hC.ne']
      unfold M
      ring

end PrimeCover.SieveTree.Interior
