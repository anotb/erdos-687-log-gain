/-
Copyright 2026 The Formal Conjectures Authors (covering and Jacobsthal definitions).
Copyright 2026 Rahil Banthia (adaptation of those definitions).
Copyright 2026 Hoonseok Yoon (new statements and definitions).
SPDX-License-Identifier: Apache-2.0

The first four definitions follow the Palomar challenge of Banthia.
Changes here include a new namespace, quantitative survivor counts, arbitrary
fixed real logarithmic exponents and direct bounds with explicit witnesses.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section

/-! # Statement layer for logarithmic powers in prime coverings

Each target is a proposition. This file makes no assertion that a target holds.
-/

noncomputable section
open Filter Asymptotics
namespace PrimeCover

def Covered (x y : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]

def Y (x : ℕ) : ℕ := sSup {y : ℕ | Covered x y}

def IsJacobsthalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

def h (k : ℕ) : ℕ := sInf {m : ℕ | IsJacobsthalBound k m}

def primesUpTo (x : ℕ) : Finset ℕ :=
  (Finset.Icc 2 x).filter Nat.Prime

def survivors (x N : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => ∀ p ∈ primesUpTo x, ¬ n ≡ a p [MOD p]

def w (z : ℝ) : ℝ := Real.log z / (Real.log (Real.log z)) ^ 2
def B (z : ℝ) : ℝ := Real.log z / Real.log (w z)
def V₀ (z : ℝ) : ℝ :=
  ∏ p ∈ primesUpTo ⌊w z⌋₊, (1 - 1 / (p : ℝ))

def scale (a z : ℝ) : ℝ := z ^ 2 / (Real.log z) ^ a
def lengthAt (a z : ℝ) : ℕ := ⌊scale a z⌋₊

/-- An absolute positive coefficient. The starting point may depend on a. -/
def Survival : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 2 ≤ a → ∀ᶠ z : ℝ in atTop,
    ∀ f : ℕ → ℕ,
      c * (lengthAt a z : ℝ) * V₀ z / (B z) ^ 2 ≤
        ((survivors ⌊z⌋₊ (lengthAt a z) f).card : ℝ)

/-- Direct forms prevent a supremum or infimum default value from helping. -/
def CoveringDirect : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
    Covered x y → (y : ℝ) < scale a x

def JacobsthalDirect : Prop :=
  ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    ∃ m : ℕ, IsJacobsthalBound k m ∧ (m : ℝ) ≤ C * scale b k

def Covering : Prop :=
  ∀ a : ℝ, 0 < a →
    (fun x : ℕ => (Y x : ℝ)) =O[atTop] (fun x : ℕ => scale a x)

def Jacobsthal : Prop :=
  ∀ b : ℝ, 0 < b →
    (fun k : ℕ => (h k : ℝ)) =O[atTop] (fun k : ℕ => scale b k)

def Main : Prop :=
  Survival ∧ CoveringDirect ∧ JacobsthalDirect ∧ Covering ∧ Jacobsthal

end PrimeCover
