/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Depth

@[expose] public section

/-! # The descendant envelope

A pair of admissible steps retains a third of the residual parameter.
We use that estimate on the prefix of a given cardinality, which has
maximal product among all subsets of that size.
-/

noncomputable section
namespace PrimeCover.SieveTree

private def weight (n : ℕ) : ℝ := (9 : ℝ) ^ ((n : ℝ) / 4)

private theorem weight_ge (n : ℕ) : 1 ≤ weight n :=
  Real.one_le_rpow (by norm_num) (div_nonneg (Nat.cast_nonneg _) (by norm_num))

private theorem weight_two (n : ℕ) : weight (n + 2) = weight n * 3 := by
  have hs : (9 : ℝ) ^ ((1 : ℝ) / 2) = 3 := by
    rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold weight
  rw [show (((n + 2 : ℕ) : ℝ) / 4) = (n : ℝ) / 4 + 1 / 2 by push_cast; ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 9), hs]

private theorem weight_estimate {s : ℕ} {a K r₀ r : ℝ}
    (hK : 12 * (9 : ℝ) ^ a ≤ K) (hinit : K / 3 < r₀)
    (hdec : r₀ ≤ 2 * weight s * r) (hfloor : 2 ≤ r) :
    a + 1 - r ≤ (s : ℝ) / 4 := by
  by_cases hv : 0 ≤ a - (s : ℝ) / 4
  · have hlog : (1 : ℝ) / 2 ≤ Real.log 9 := by
      have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9⁻¹)
      rw [Real.log_inv] at hl
      norm_num at hl
      linarith
    have hpow : 2 * (9 : ℝ) ^ (a - (s : ℝ) / 4) ≤ r := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 9), ← mul_div_assoc]
      apply (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
      unfold weight at hdec
      linarith
    have hlin := Real.add_one_le_exp (Real.log 9 * (a - (s : ℝ) / 4))
    rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9)] at hlin
    linarith [mul_le_mul_of_nonneg_right hlog hv]
  · linarith

/-- Numerical form of the envelope. Only the prefix ending at s is used. -/
theorem residual_envelope {s : ℕ} {a K : ℝ} (r : ℕ → ℝ)
    (hK : 12 * (9 : ℝ) ^ a ≤ K) (hinit : K / 3 < r 0)
    (hfloor : ∀ n ≤ s, 2 ≤ r n) (hfirst : 1 ≤ s → r 0 ≤ 2 * r 1)
    (htwo : ∀ n, n + 2 ≤ s → r n ≤ 3 * r (n + 2)) :
    a - 0.01 - r s ≤ (s : ℝ) / 4 - 1 := by
  have hdec : ∀ n ≤ s, r 0 ≤ 2 * weight n * r n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero =>
      intro hn
      nlinarith [weight_ge 0, hfloor 0 hn]
    | one =>
      intro hn
      nlinarith [weight_ge 1, hfloor 1 hn, hfirst hn]
    | more n ih _ =>
      intro hn
      rw [weight_two]
      calc
        r 0 ≤ 2 * weight n * r n := ih (by omega)
        _ ≤ 2 * weight n * (3 * r (n + 2)) :=
          mul_le_mul_of_nonneg_left (htwo n hn) (by linarith [weight_ge n])
        _ = _ := by ring
  linarith [weight_estimate hK hinit (hdec s le_rfl) (hfloor s le_rfl)]

/-- The appended primes are listed in the order of travel from v to u. -/
inductive Descent (f : ℕ → ℕ) (z : ℝ) : Node → List ℕ → Node → Prop
  | nil (v : Node) : Descent f z v [] v
  | cons {v u : Node} {p : ℕ} {ps : List ℕ} :
      p ∈ children (admission z) v → Descent f z (child f v p) ps u →
      Descent f z v (p :: ps) u

variable {f : ℕ → ℕ} {K N p : ℕ} {a z : ℝ} {v u : Node} {ps : List ℕ}

theorem Descent.safe (h : Descent f z v ps u) (hz : LargeAt K z) (hv : Safe z v) :
    Safe z u := by
  induction h with
  | nil => exact hv
  | cons hp _ ih => exact ih (hv.step hz f hp)

theorem Descent.prod_path (h : Descent f z v ps u) :
    u.path.prod = v.path.prod * ps.prod := by
  induction h with
  | nil => simp
  | cons hp _ ih => rw [ih]; simp only [child, List.prod_cons]; ring

theorem Descent.available (h : Descent f z v ps u) : ∀ q ∈ ps, q ∈ v.available := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact children_subset _ _ hp
    · exact (Finset.mem_filter.mp (ih q hq)).1

theorem Descent.decreasing (h : Descent f z v ps u) : ps.Pairwise (· > ·) := by
  induction h with
  | nil => simp
  | cons hp htail ih =>
    exact List.pairwise_cons.mpr ⟨fun q hq => (Finset.mem_filter.mp (htail.available q hq)).2, ih⟩

theorem Descent.prefix (h : Descent f z v ps u) (s : ℕ) :
    ∃ t, Descent f z v (ps.take s) t := by
  induction h generalizing s with
  | nil => simp only [List.take_nil]; exact ⟨_, .nil _⟩
  | cons hp _ ih =>
    cases s with
    | zero => exact ⟨_, .nil _⟩
    | succ n =>
      obtain ⟨t, ht⟩ := ih n
      exact ⟨t, .cons hp ht⟩

private theorem Descent.decay (h : Descent f z v ps u) (hz : LargeAt K z)
    (hv : Safe z v) (hne : v.path ≠ []) :
    residual z v ≤ 2 * weight ps.length * residual z u := by
  induction ps using List.twoStepInduction generalizing v with
  | nil =>
    cases h
    simp only [List.length_nil]
    nlinarith [weight_ge 0, hv.floor]
  | singleton p =>
    cases h with
    | cons hp ht =>
      cases ht
      have hs := hv.step_bounds hz f hne hp
      have hf := (hv.step hz f hp).floor
      simp only [List.length_cons, List.length_nil]
      rcases Nat.even_or_odd v.path.length with he | ho
      · nlinarith [hs.1 he, weight_ge 1]
      · nlinarith [hs.2 ho, weight_ge 1]
  | cons_cons p q tail ih _ =>
    cases h with
    | cons hp h₁ =>
      cases h₁ with
      | cons hq ht =>
        have hdec := ih ht ((hv.step hz f hp).step hz f hq) (by simp [child])
        simp only [List.length_cons, weight_two]
        linarith [hv.two_steps hz f hne hp hq]

theorem Descent.residual_bound (h : Descent f z v ps u) (hz : LargeAt K z)
    (hv : Safe z v) (hne : v.path ≠ []) (hK : 12 * (9 : ℝ) ^ a ≤ K)
    (hinit : (K : ℝ) / 3 < residual z v) :
    a + 1 - residual z u ≤ (ps.length : ℝ) / 4 :=
  weight_estimate hK hinit (h.decay hz hv hne) (h.safe hz hv).floor

private theorem prod_le_prefix {xs ys : List ℕ} (h : xs.Sublist ys)
    (hs : ys.Pairwise (· > ·)) : xs.prod ≤ (ys.take xs.length).prod := by
  induction ys generalizing xs with
  | nil =>
    have hx := h.length_le
    simp at hx
    simp [hx]
  | cons y ys ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      obtain ⟨hl, hr⟩ := List.pairwise_cons.mp hs
      have hxy : x ≤ y := by
        rcases List.mem_cons.mp (h.subset List.mem_cons_self) with rfl | hx
        · exact le_rfl
        · exact (hl x hx).le
      simp only [List.length_cons, List.take_succ_cons, List.prod_cons]
      exact Nat.mul_le_mul hxy (ih h.tail hr)

theorem Descent.product_bound (h : Descent f z v ps u) (hz : LargeAt K z)
    (hv : Safe z v) (hne : v.path ≠ []) (hK : 12 * (9 : ℝ) ^ a ≤ K)
    (hinit : (K : ℝ) / 3 < residual z v) (hA : 0 < lengthAt a z) (hE : shift a z ≤ a + 1) :
    (ps.prod : ℝ) ≤ ((lengthAt a z : ℝ) / v.path.prod) * (w z) ^ ((ps.length : ℝ) / 4) := by
  have hu := h.safe hz hv
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hu.prod_pos
  have hw := zero_lt_one.trans hz.one_lt_w
  have hL := div_pos (Nat.cast_pos.mpr hA) hp
  have hpow := Real.rpow_pos_of_pos hw ((ps.length : ℝ) / 4)
  have hb : -((ps.length : ℝ) / 4) ≤
      Real.log ((lengthAt a z : ℝ) / u.path.prod) / Real.log (w z) := by
    linarith [h.residual_bound hz hv hne hK hinit, residual_shift hz.ref_pos hA hu.prod_pos]
  have hmul : 1 ≤ ((lengthAt a z : ℝ) / u.path.prod) * (w z) ^ ((ps.length : ℝ) / 4) := by
    apply (Real.log_nonneg_iff (mul_pos hL hpow)).mp
    rw [Real.log_mul hL.ne' hpow.ne', Real.log_rpow hw]
    linarith [(le_div_iff₀ (Real.log_pos hz.one_lt_w)).mp hb]
  rw [div_mul_eq_mul_div] at hmul ⊢
  apply (le_div_iff₀ (Nat.cast_pos.mpr hv.prod_pos)).mpr
  rw [one_le_div hp, h.prod_path, Nat.cast_mul, mul_comm (v.path.prod : ℝ)] at hmul
  exact hmul

/-- Product envelope for every subset of an admissible path starting at an entry. -/
theorem entry_envelope (hi : Included f z N v) (hz : LargeAt K z)
    (hp : p ∈ children (admission z) v)
    (hbefore : (K : ℝ) < residual z v) (hafter : residual z (child f v p) ≤ K)
    (h : Descent f z (child f v p) ps u)
    (hK : 12 * (9 : ℝ) ^ a ≤ K) (hA : 0 < lengthAt a z) (hE : shift a z ≤ a + 1)
    (U : Finset ℕ) (hU : U ⊆ ps.toFinset) :
    (∏ q ∈ U, (q : ℝ)) ≤ ((lengthAt a z : ℝ) / (child f v p).path.prod) *
      (w z) ^ ((U.card : ℝ) / 4) := by
  let xs := ps.filter (fun q => decide (q ∈ U))
  have hs : xs.Sublist ps := List.filter_sublist
  have hnd := (h.decreasing.sublist hs).nodup
  have hx : xs.toFinset = U := by
    ext q
    simp only [xs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hq => ⟨List.mem_toFinset.mp (hU hq), hq⟩⟩
  obtain ⟨t, ht⟩ := h.prefix xs.length
  have hlen : (ps.take xs.length).length = xs.length := by
    rw [List.length_take, min_eq_left hs.length_le]
  have hinit := (entry_bounds hi hz hp hbefore hafter).2.1
  have hb := ht.product_bound hz ((hi.safe hz).step hz f hp) (by simp [child]) hK hinit hA hE
  rw [hlen] at hb
  rw [← hx, List.toFinset_card_of_nodup hnd, ← Nat.cast_prod, List.prod_toFinset _ hnd]
  rw [show (fun i : ℕ => i) = id by rfl, List.map_id]
  exact (Nat.cast_le.mpr (prod_le_prefix hs h.decreasing)).trans hb

open Filter

/-- The floor of the counting length loses at most a factor two. -/
private theorem length_log_le (hz : LargeAt K z) (hscale : 1 ≤ scale a z) :
    Real.log ((lengthAt 2 z : ℝ) / lengthAt a z) ≤
      Real.log 2 + (a - 2) * Real.log (Real.log z) := by
  have hx := zero_lt_one.trans hz.one_lt
  have hl := Real.log_pos hz.one_lt
  have hA : 0 < (lengthAt a z : ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hscale)
  have hN : 0 < (lengthAt 2 z : ℝ) := Nat.cast_pos.mpr hz.ref_pos
  have hS : 0 < scale 2 z := div_pos (pow_pos hx _) (Real.rpow_pos_of_pos hl _)
  have hT : 0 < scale a z / 2 := half_pos (zero_lt_one.trans_le hscale)
  have hdiv : (lengthAt 2 z : ℝ) / lengthAt a z ≤ scale 2 z / (scale a z / 2) := by
    refine div_le_div₀ hS.le (Nat.floor_le hS.le) hT ?_
    have h₁ : (1 : ℝ) ≤ lengthAt a z := by exact_mod_cast Nat.floor_pos.mpr hscale
    have h₂ : scale a z < (lengthAt a z : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  refine (Real.log_le_log (div_pos hN hA) hdiv).trans ?_
  rw [Real.log_div hS.ne' hT.ne', Real.log_div (zero_lt_one.trans_le hscale).ne' two_ne_zero]
  unfold scale
  rw [Real.log_div (pow_pos hx _).ne' (Real.rpow_pos_of_pos hl _).ne',
    Real.log_div (pow_pos hx _).ne' (Real.rpow_pos_of_pos hl _).ne',
    Real.log_rpow hl, Real.log_rpow hl]
  exact le_of_eq (by ring)

/-- With the reference length fixed at exponent two, the shift is eventually
at most the actual counting exponent. This holds for every fixed real a. -/
theorem eventually_shift_le (a : ℝ) :
    ∀ᶠ z : ℝ in atTop, 0 < lengthAt a z ∧ shift a z ≤ a := by
  have hll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlll := Real.tendsto_log_atTop.comp hll
  filter_upwards [eventually_LargeAt 0, (tendsto_scale_atTop a).eventually (eventually_ge_atTop 1),
    hll.eventually (eventually_gt_atTop 1), hlll.eventually (eventually_ge_atTop 1),
    ((tendsto_exp_div_rpow_atTop 1).comp hlll).eventually (eventually_ge_atTop (200 * a + 200))]
    with z hz hs h₁ h₂ h₃
  change 1 < Real.log (Real.log z) at h₁
  change 1 ≤ Real.log (Real.log (Real.log z)) at h₂
  have h₁' := zero_lt_one.trans h₁
  simp only [Function.comp_apply, Real.rpow_one, Real.exp_log h₁'] at h₃
  have h₄ := (le_div_iff₀ (Real.log_pos h₁)).mp h₃
  refine ⟨Nat.floor_pos.mpr hs, ?_⟩
  unfold shift
  rw [← le_sub_iff_add_le', div_le_iff₀ (Real.log_pos hz.one_lt_w)]
  refine (length_log_le hz hs).trans ?_
  rw [w, Real.log_div (Real.log_pos hz.one_lt).ne' (pow_pos h₁' _).ne', Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos zero_lt_two]

theorem Included.available_prime (hi : Included f z N v) {q : ℕ} (hq : q ∈ v.available) :
    q.Prime := by
  induction hi with
  | base => exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
  | step _ _ ih => exact ih (Finset.mem_filter.mp hq).1

theorem Descent.cost (h : Descent f z v ps u) (hz : LargeAt K z) (hv : Safe z v) :
    (ps.length : ℝ) + residual z u ≤ residual z v := by
  induction h with
  | nil => simp
  | cons hp ht ih =>
    have ha := children_subset (admission z) _ hp
    have hcost := ih (hv.step hz f hp)
    rw [residual_child f hz.ref_pos hv.prod_pos (hv.prime_pos hz.one_lt_w ha)] at hcost
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hv.exponent_gt hz.one_lt_w ha]

/-- Full envelope for the admitted tree, uniformly in the assignment and entry.
The length bound and the upper endpoint for the primes are slightly stronger
than the bounds with K+1 used in the paper. -/
theorem eventually_entry_envelope {a : ℝ} {K : ℕ} (hK : 12 * (9 : ℝ) ^ a ≤ K) :
    ∀ᶠ z : ℝ in atTop, ∀ {f : ℕ → ℕ} {N : ℕ} {v : Node} {p : ℕ} {ps : List ℕ} {u : Node},
      Included f z N v → p ∈ children (admission z) v →
      (K : ℝ) < residual z v → residual z (child f v p) ≤ K →
      Descent f z (child f v p) ps u →
      ps.length + 2 ≤ K ∧
      (∀ q ∈ ps, q.Prime ∧ w z < (q : ℝ) ∧ (q : ℝ) ≤ w z ^ K) ∧
      (∀ U : Finset ℕ, U ⊆ ps.toFinset →
        (∏ q ∈ U, (q : ℝ)) ≤ ((lengthAt a z : ℝ) / (child f v p).path.prod) *
          (w z) ^ ((U.card : ℝ) / 4)) := by
  filter_upwards [eventually_LargeAt K, eventually_shift_le a] with z hz hshift
  intro f N v p ps u hi hp hbefore hafter h
  have hc := (hi.safe hz).step hz f hp
  refine ⟨?_, ?_, entry_envelope hi hz hp hbefore hafter h hK hshift.1 (by linarith [hshift.2])⟩
  · have hb : (ps.length : ℝ) + 2 ≤ (K : ℝ) := by
      linarith [h.cost hz hc, (h.safe hz hc).floor]
    exact_mod_cast hb
  · intro q hq
    have ha := h.available q hq
    have hw := zero_lt_one.trans hz.one_lt_w
    refine ⟨(hi.step hp).available_prime ha, hc.large q ha, ?_⟩
    have hqle : q < p := (Finset.mem_filter.mp ha).2
    have hsmall := (entry_bounds hi hz hp hbefore hafter).2.2.trans hafter
    have hle := (div_le_iff₀ (Real.log_pos hz.one_lt_w)).mp hsmall
    refine (Nat.cast_le.mpr hqle.le).trans ?_
    apply (Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hqle)) (pow_pos hw _)).mp
    rw [Real.log_pow]
    exact hle

/-! ## The finite sampling family -/

def paths (f : ℕ → ℕ) (z : ℝ) : ℕ → Node → Finset (List ℕ)
  | 0, _ => {[]}
  | m + 1, v => (children (admission z) v).biUnion fun p =>
      (paths f z m (child f v p)).image (List.cons p)

variable {m : ℕ} {T : Finset ℕ}

private theorem mem_paths : ps ∈ paths f z m v ↔ ps.length = m ∧ ∃ u, Descent f z v ps u := by
  induction m generalizing ps v with
  | zero =>
    simp only [paths, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun e => ⟨e, by rw [e]; exact ⟨_, .nil _⟩⟩, And.left⟩
  | succ m ih =>
    simp only [paths, Finset.mem_biUnion, Finset.mem_image, ih]
    constructor
    · rintro ⟨q, hq, qs, ⟨hlen, u, hu⟩, rfl⟩
      exact ⟨by simp [hlen], u, .cons hq hu⟩
    · rintro ⟨hlen, u, hu⟩
      cases hu with
      | nil => simp at hlen
      | cons hp ht =>
        exact ⟨_, hp, _, ⟨Nat.succ.inj hlen, _, ht⟩, rfl⟩

/-- Family of m-element subsets appended to v in decreasing order. -/
def family (f : ℕ → ℕ) (z : ℝ) (m : ℕ) (v : Node) : Finset (Finset ℕ) :=
  (paths f z m v).image List.toFinset

theorem mem_family : T ∈ family f z m v ↔
    ∃ ps u, Descent f z v ps u ∧ ps.length = m ∧ ps.toFinset = T := by
  simp only [family, Finset.mem_image, mem_paths]
  constructor
  · rintro ⟨ps, ⟨hl, u, hu⟩, hT⟩
    exact ⟨ps, u, hu, hl, hT⟩
  · rintro ⟨ps, u, hu, hl, hT⟩
    exact ⟨ps, ⟨hl, u, hu⟩, hT⟩

theorem family_card (hT : T ∈ family f z m v) : T.card = m := by
  obtain ⟨ps, u, hu, hl, rfl⟩ := mem_family.mp hT
  exact (List.toFinset_card_of_nodup hu.decreasing.nodup).trans hl

private theorem paths_sum (wt : Node → ℝ) (G : List ℕ → ℝ)
    (hw : ∀ ps u, Descent f z v ps u → ps.length = m → G ps = wt u) :
    (∑ ps ∈ paths f z m v, G ps) = depthTotal f (admission z) wt m v := by
  induction m generalizing v G with
  | zero =>
    rw [paths, Finset.sum_singleton, depthTotal]
    exact hw [] v (.nil _) rfl
  | succ m ih =>
    rw [paths, depthTotal, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_image (fun xs _ ys _ he => (List.cons.inj he).2)]
      apply ih
      intro qs u hu hl
      exact hw _ _ (.cons hq hu) (by simp [hl])
    · intro p _ q _ hne
      apply Finset.disjoint_left.mpr
      intro xs hx hy
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, _, he⟩ := Finset.mem_image.mp hy
      exact hne (List.cons.inj he.symm).1

/-- Grouping by the set of primes introduces no multiplicity. -/
theorem family_sum (wt : Node → ℝ) (G : Finset ℕ → ℝ)
    (hw : ∀ ps u, Descent f z v ps u → ps.length = m → G ps.toFinset = wt u) :
    (∑ T ∈ family f z m v, G T) = depthTotal f (admission z) wt m v := by
  rw [family, Finset.sum_image]
  · exact paths_sum wt (fun ps => G ps.toFinset) hw
  · intro xs hx ys hy he
    obtain ⟨_, h₁⟩ := (mem_paths.mp hx).2
    obtain ⟨_, h₂⟩ := (mem_paths.mp hy).2
    apply h₁.decreasing.eq_of_mem_iff h₂.decreasing
    intro q
    rw [← List.mem_toFinset, ← List.mem_toFinset, he]

theorem Descent.points (h : Descent f z v ps u) :
    u.points = v.points.filter fun n => ∀ p ∈ ps.toFinset, n ≡ f p [MOD p] := by
  induction h with
  | nil => simp
  | cons hp ht ih =>
    rw [ih]
    ext n
    simp [child, and_assoc]

/-- The actual depth total is a sum of simultaneous hit counts. -/
theorem family_count (f : ℕ → ℕ) (z : ℝ) (m : ℕ) (v : Node) :
    (∑ T ∈ family f z m v,
      ((v.points.filter fun n => ∀ p ∈ T, n ≡ f p [MOD p]).card : ℝ)) =
    depthTotal f (admission z) raw m v := by
  apply family_sum
  intro ps u hu _
  rw [raw, hu.points]

/-- The harmonic depth total is the reciprocal product sum over the same family. -/
theorem family_harmonic (f : ℕ → ℕ) (z : ℝ) (m : ℕ) (v : Node) (hv : 0 < v.path.prod) :
    (∑ T ∈ family f z m v, 1 / ∏ q ∈ T, (q : ℝ)) = harmonic f (admission z) m v := by
  have hone : mass v.path.prod v = 1 := div_self (Nat.cast_pos.mpr hv).ne'
  have htot := depthTotal_mass f (admission z) v.path.prod m v
  rw [hone, one_mul] at htot
  rw [← htot]
  apply family_sum
  intro ps u hu _
  rw [mass, hu.prod_path, Nat.cast_mul, ← div_div, div_self (Nat.cast_pos.mpr hv).ne',
    ← Nat.cast_prod, List.prod_toFinset _ hu.decreasing.nodup]
  rw [show (fun i : ℕ => i) = id by rfl, List.map_id]

/-- Set version of the envelope, including the empty family member at depth zero. -/
theorem eventually_family_envelope {a : ℝ} {K : ℕ} (hK : 12 * (9 : ℝ) ^ a ≤ K) :
    ∀ᶠ z : ℝ in atTop, ∀ {f : ℕ → ℕ} {N : ℕ} {v : Node} {p m : ℕ} {T : Finset ℕ},
      Included f z N v → p ∈ children (admission z) v →
      (K : ℝ) < residual z v → residual z (child f v p) ≤ K →
      T ∈ family f z m (child f v p) →
      T.card = m ∧ m + 2 ≤ K ∧
      (∀ q ∈ T, q.Prime ∧ w z < (q : ℝ) ∧ (q : ℝ) ≤ w z ^ K) ∧
      (∀ U : Finset ℕ, U ⊆ T →
        (∏ q ∈ U, (q : ℝ)) ≤ ((lengthAt a z : ℝ) / (child f v p).path.prod) *
          (w z) ^ ((U.card : ℝ) / 4)) := by
  filter_upwards [eventually_entry_envelope hK] with z hz
  intro f N v p m T hi hp hbefore hafter hT
  refine ⟨family_card hT, ?_⟩
  obtain ⟨ps, u, h, rfl, rfl⟩ := mem_family.mp hT
  obtain ⟨hlen, hall, henv⟩ := hz hi hp hbefore hafter h
  exact ⟨hlen, fun q hq => hall q (List.mem_toFinset.mp hq), henv⟩

end PrimeCover.SieveTree
