/-
Copyright 2026 OpenAI and Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0

Adapted from OpenAI's Jacobsthal development, revision
fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb, in particular
Paths.CanonicalKeyWitness and Estimates.CanonicalCorrectionSum.
The change allows an arbitrary choice of whole first-prime bins.
-/
module

public import IntervalSieve.GroupedMask
public import OAI.NumberTheory.Jacobsthal.Paths.CanonicalKeyWitness

@[expose] public section

/-! # Restricting the sum over stopped words by their first bin

A word in a canonical group has the form `pre ++ p :: tail`.
If `pre` is nonempty then its first entry is fixed. Otherwise the
varying prime p is in the fixed tag bin. In either case a mask on
the first bin retains the whole group or discards the whole group.
-/
noncomputable section
namespace PrimeCover.Moving
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open scoped _root_.Erdos970
open PrimeHistories CanonicalStopKey CanonicalStopPartition ActualStopGroupFiber
open LogarithmicBinScale LogarithmicBinLabels LogarithmicBinPartition
open FrozenPrimeGroup

variable {w top xi : ℝ}

theorem first_label_of_group (hw : 1 < w) (htop : w < top) (hxi : 0 < xi)
    {a : ℕ → ℕ} {k : Key (binCount w top xi)} {ps : List ℕ}
    (hp : ps ∈ keyGroup w top xi a k) :
    label (zero_lt_one.trans hw) htop hxi (ps.headD 0) =
      (k.pre.map (label (zero_lt_one.trans hw) htop hxi)).headD k.tag.bin := by
  obtain ⟨p, hb, _, rfl⟩ := (mem_frozenGroup _ _ _ _ _ _ ps).mp hp
  have he := (bin_mem_iff_label (zero_lt_one.trans hw) htop hxi k.tag.bin p).mp hb
  exact IntervalSieve.first_bin (label (zero_lt_one.trans hw) htop hxi) k.pre k.tail he.2.2.2

/-- Positivity for a union of whole groups. The signs are only required
after summation within each canonical group. -/
theorem first_bin_correction (Y : ℕ) (w top Cs eta Clen B xi b₀ b₁ mu : ℝ)
    (hw : 1 < w) (htop : w < top) (hxi : 0 < xi) (hC : 0 ≤ Clen)
    (a : ℕ → ℕ) (z : Node) (mask : Fin (binCount w top xi) → Bool)
    (F : List ℕ → ℝ)
    (hkeys : ∀ k ∈ keys Y w top Cs eta Clen B xi b₀ b₁ mu hw htop hxi a z,
      0 ≤ ∑ ps ∈ keyGroup w top xi a k, F ps) :
    0 ≤ ∑ ps ∈ family Y w top Cs eta Clen B xi b₀ b₁ mu hw htop hxi a z,
      if mask (label (zero_lt_one.trans hw) htop hxi (ps.headD 0)) then F ps else 0 := by
  rw [sum_over_groups Y w top Cs eta Clen B xi b₀ b₁ mu hw htop hxi hC a z]
  refine Finset.sum_nonneg fun k hk => ?_
  refine IntervalSieve.masked_sign
    (fun ps : List ℕ => mask (label (zero_lt_one.trans hw) htop hxi (ps.headD 0)))
    (mask ((k.pre.map (label (zero_lt_one.trans hw) htop hxi)).headD k.tag.bin)) ?_ (hkeys k hk)
  intro ps hps
  exact congrArg mask (first_label_of_group hw htop hxi hps)

end PrimeCover.Moving
