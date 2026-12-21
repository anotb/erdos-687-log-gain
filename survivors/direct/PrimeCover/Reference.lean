/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Tree

@[expose] public section

/-! # Normalisation and the two lengths

The residual parameter and child admission use exponent two. The mass uses
the chosen counting exponent. After normalisation the polynomial depends
only on the path and available primes.
-/

noncomputable section
namespace PrimeCover.SieveTree

/-- A total mass M is divided by the product of the primes on the path. -/
def mass (M : ℝ) (v : Node) : ℝ := M / (v.path.prod : ℝ)

/-- The weight at a vertex for the actual counting length. -/
def sieveMass (a z : ℝ) : Node → ℝ := mass ((lengthAt a z : ℝ) * V₀ z)

def exponent (z : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log (w z)

def residual (z : ℝ) (v : Node) : ℝ :=
  Real.log ((lengthAt 2 z : ℝ) / v.path.prod) / Real.log (w z) + 1.99

def H₀ (x : ℝ) : ℝ := max (2 * x) (x + 2)

/-- This test is used only at odd depth. Even nodes include every available prime. -/
def admission (z : ℝ) (v : Node) (p : ℕ) : Bool :=
  decide (H₀ (exponent z p) ≤ residual z v - exponent z p)

def shift (a z : ℝ) : ℝ :=
  1.99 + Real.log ((lengthAt 2 z : ℝ) / lengthAt a z) / Real.log (w z)

@[simp] theorem mass_root (M : ℝ) (f : ℕ → ℕ) (small x N : ℕ) :
    mass M (root f small x N) = M := by
  simp [mass, root]

theorem mass_child (M : ℝ) (f : ℕ → ℕ) (v : Node) (p : ℕ) :
    mass M (child f v p) = mass M v / p := by
  simp only [mass, child, List.prod_cons, Nat.cast_mul, div_div, mul_comm]

theorem residual_child {z : ℝ} (f : ℕ → ℕ) {v : Node} {p : ℕ}
    (hN : 0 < lengthAt 2 z) (hd : 0 < v.path.prod) (hp : 0 < p) :
    residual z (child f v p) = residual z v - exponent z p := by
  have hpos : 0 < mass (lengthAt 2 z) v :=
    div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hd)
  change Real.log (mass (lengthAt 2 z) (child f v p)) / Real.log (w z) + 1.99 =
    Real.log (mass (lengthAt 2 z) v) / Real.log (w z) + 1.99 - exponent z p
  rw [mass_child, Real.log_div hpos.ne' (Nat.cast_pos.mpr hp).ne', sub_div, exponent]
  abel

theorem residual_shift {a z : ℝ} {v : Node}
    (hN : 0 < lengthAt 2 z) (hA : 0 < lengthAt a z) (hd : 0 < v.path.prod) :
    residual z v - Real.log ((lengthAt a z : ℝ) / v.path.prod) / Real.log (w z) =
      shift a z := by
  have hx : (lengthAt 2 z : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hy : (lengthAt a z : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA).ne'
  have hv : (v.path.prod : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [residual, shift, Real.log_div hx hv, Real.log_div hy hv, Real.log_div hx hy]
  simp only [sub_div]
  abel

theorem odd_child_iff {z : ℝ} (f : ℕ → ℕ) {v : Node} {p : ℕ}
    (hodd : Odd v.path.length) (hN : 0 < lengthAt 2 z)
    (hd : 0 < v.path.prod) (hp : 0 < p) :
    p ∈ children (admission z) v ↔ p ∈ v.available ∧
      H₀ (exponent z p) ≤ residual z (child f v p) := by
  rw [residual_child f hN hd hp]
  simp only [children, ite_eq_right (Nat.not_even_iff_odd.mpr hodd), Finset.mem_filter,
    admission, decide_eq_true_eq]

variable (f : ℕ → ℕ) (admit : Node → ℕ → Bool)

/-- Sum of reciprocals of the products of m additional primes. -/
def harmonic : ℕ → Node → ℝ
  | 0, _ => 1
  | m + 1, v => ∑ p ∈ children admit v, harmonic m (child f v p) / p

def polynomialAt (n : ℕ) (v : Node) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * harmonic f admit m v

def polynomial (v : Node) : ℝ := polynomialAt f admit v.available.card v

theorem depthTotal_mass (M : ℝ) (m : ℕ) (v : Node) :
    depthTotal f admit (mass M) m v = mass M v * harmonic f admit m v := by
  induction m generalizing v with
  | zero => simp [depthTotal, harmonic]
  | succ m ih =>
    simp only [depthTotal, harmonic, ih, mass_child, Finset.mul_sum,
      div_mul_eq_mul_div, mul_div_assoc]

theorem alternating_mass (M : ℝ) (n : ℕ) (v : Node) :
    alternating f admit (mass M) n v = mass M v * polynomialAt f admit n v := by
  unfold alternating polynomialAt
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [depthTotal_mass, mul_left_comm]

theorem reference_mass (M : ℝ) (v : Node) :
    reference f admit (mass M) v = mass M v * polynomial f admit v :=
  alternating_mass f admit M v.available.card v

theorem signed_harmonic_error (M : ℝ) {v : Node} {n : ℕ} (hn : EndsBy f admit n v) :
    -(∑ m ∈ Finset.range (n + 1),
      |depthTotal f admit raw m v - mass M v * harmonic f admit m v|) ≤
    sign v * (count f v - mass M v * polynomial f admit v) := by
  simpa only [depthLoss, depthTotal_mass, reference_mass] using
    signed_depth_error f admit (mass M) hn

theorem polynomialAt_succ (n : ℕ) (v : Node) :
    polynomialAt f admit (n + 1) v =
      1 - ∑ p ∈ children admit v, polynomialAt f admit n (child f v p) / p := by
  unfold polynomialAt
  rw [Finset.sum_range_succ', add_comm, sub_eq_add_neg]
  simp only [harmonic, pow_zero, one_mul, pow_succ, mul_neg_one, neg_mul, div_eq_mul_inv,
    Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem polynomialAt_eq_of_endsBy {v : Node} {m n : ℕ}
    (hm : EndsBy f admit m v) (hn : EndsBy f admit n v) :
    polynomialAt f admit m v = polynomialAt f admit n v := by
  induction m generalizing v n with
  | zero =>
    change children admit v = ∅ at hm
    cases n with
    | zero => rfl
    | succ n =>
      rw [polynomialAt_succ, hm]
      simp [polynomialAt, harmonic]
  | succ m ih =>
    cases n with
    | zero =>
      change children admit v = ∅ at hn
      rw [polynomialAt_succ, hn]
      simp [polynomialAt, harmonic]
    | succ n =>
      rw [polynomialAt_succ, polynomialAt_succ]
      refine congrArg (fun t : ℝ => 1 - t) (Finset.sum_congr rfl ?_)
      intro p hp
      rw [ih (hm p hp) (hn p hp)]

/-- The reference polynomial has no mass or length factor. -/
theorem polynomial_step (v : Node) :
    polynomial f admit v =
      1 - ∑ p ∈ children admit v, polynomial f admit (child f v p) / p := by
  have ht : EndsBy f admit (v.available.card + 1) v := endsBy_of_card f admit (Nat.le_succ _)
  unfold polynomial
  rw [polynomialAt_eq_of_endsBy f admit (endsBy_of_card f admit le_rfl) ht, polynomialAt_succ]
  refine congrArg (fun t : ℝ => 1 - t) (Finset.sum_congr rfl ?_)
  intro p hp
  rw [polynomialAt_eq_of_endsBy f admit (ht p hp) (endsBy_of_card f admit le_rfl)]

theorem children_congr {z : ℝ} {u v : Node} (hp : u.path = v.path)
    (ha : u.available = v.available) :
    children (admission z) u = children (admission z) v := by
  cases u
  cases v
  simp only at hp ha
  cases hp
  cases ha
  rfl

/-- For the specified tree, arbitrary assignments and different initial point
sets produce exactly the same harmonic sums as long as their prime data agree. -/
theorem harmonic_congr (g : ℕ → ℕ) (z : ℝ) {u v : Node}
    (hp : u.path = v.path) (ha : u.available = v.available) (m : ℕ) :
    harmonic f (admission z) m u = harmonic g (admission z) m v := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih =>
    rw [harmonic, harmonic]
    refine Finset.sum_congr (children_congr hp ha) ?_
    intro p _
    have hpath : (child f u p).path = (child g v p).path := by simp only [child, hp]
    have havail : (child f u p).available = (child g v p).available := by simp only [child, ha]
    rw [ih hpath havail]

theorem polynomial_congr (g : ℕ → ℕ) (z : ℝ) {u v : Node}
    (hp : u.path = v.path) (ha : u.available = v.available) :
    polynomial f (admission z) u = polynomial g (admission z) v := by
  unfold polynomial polynomialAt
  rw [ha]
  apply Finset.sum_congr rfl
  intro m _
  rw [harmonic_congr f g z hp ha]

/-- The actual mass at the root multiplies the fixed polynomial evaluated on
the reference tree. The latter can be computed using the zero assignment. -/
theorem root_reference_eq (a z : ℝ) (small x N : ℕ) :
    reference f (admission z) (sieveMass a z) (root f small x N) =
      (lengthAt a z : ℝ) * V₀ z *
        polynomial (fun _ => 0) (admission z) (root (fun _ => 0) small x (lengthAt 2 z)) := by
  rw [sieveMass, reference_mass, mass_root]
  exact congrArg _ (polynomial_congr f (fun _ => 0) z (u := root f small x N)
    (v := root (fun _ => 0) small x (lengthAt 2 z)) rfl rfl)

end PrimeCover.SieveTree
