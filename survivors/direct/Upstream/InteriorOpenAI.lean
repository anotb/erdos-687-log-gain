/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.Interior
public import Upstream.HistoryOpenAI
public import OAI.NumberTheory.Jacobsthal.Sieve.LiteralModulusEnvelope
public import OAI.NumberTheory.Jacobsthal.Sieve.ReferenceExponentialTail
public import OAI.NumberTheory.Jacobsthal.Estimates.SourceCenteredGap

@[expose] public section

/-! # Interior errors from two OpenAI estimates at different lengths

The exponential tail uses OpenAI's original root and its original occupation
measure. The uniform modulus estimate, in contrast, is used at the actual
counting length. We do not use a large-gap theorem that assumes coincidence of
the two lengths.
-/

noncomputable section
open Filter OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosInverseBoxHeight ErdosCorrectionLimit ErdosSourceReferenceMargin
open ErdosInverseCounts LogarithmicBinPartition
namespace PrimeCover.SieveTree.Interior

theorem cutoff_eq (m : ℕ) : primesUpTo m = LargePrimeDeletion.cutoffPrimes m := by
  ext p
  rw [primesUpTo_eq_primesLE, Nat.mem_primesLE, LargePrimeDeletion.mem_cutoffPrimes, and_comm]

theorem euler_eq (z : ℝ) : V₀ z = SmallSieveFinite.smallEuler ⌊w z⌋₊ := by
  simp only [V₀, cutoff_eq, one_div, SmallSieveFinite.smallEuler]

theorem modulus_eq (z : ℝ) (N d : ℕ) (f : ℕ → ℕ) :
    ((modulusPoints f z N d).card : ℝ) =
      (modulusCount N (LargePrimeDeletion.cutoffPrimes ⌊w z⌋₊) f d : ℝ) := by
  have h : modulusPoints f z N d =
      modulusCandidates N (LargePrimeDeletion.cutoffPrimes ⌊w z⌋₊) f d := by
    ext n
    rw [modulusPoints, survivors, cutoff_eq, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_Icc, mem_modulusCandidates]
    simp only [Nat.ModEq, Ne, and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ => and_comm
  rw [h, modulusCount, Int.cast_natCast]

theorem input_sieve : InputSieve := by
  obtain ⟨C, W, hC, _, h⟩ :=
    ErdosModulusRelative.modulus_error_envelope 1 zero_lt_one
  refine ⟨C, hC, ?_⟩
  filter_upwards [tendsto_w_atTop.eventually (eventually_ge_atTop W)] with z hz
  intro N d f hN hd hsq hp hlog
  rw [euler_eq, modulus_eq]
  exact h (w z) hz N d f hN hd hsq hp hlog

theorem terminal_gap {z : ℝ} (hn : 0 < lengthAt 2 z) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 0 < p) :
    (PrimeHistories.terminal (w z) (sourceRootNode (1/100) z) ps).gap = wordGap z ps := by
  induction ps using List.reverseRecOn with
  | nil =>
    rw [wordGap, List.prod_nil, Nat.cast_one, div_one]
    exact (root_gap_eq z).symm
  | append_singleton ps p ih =>
    have hps : ∀ q ∈ ps, 0 < q := fun q hq => hp q (by simp [hq])
    have hp₀ : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hp p (by simp))).ne'
    have hd : (ps.prod : ℝ) ≠ 0 := (Nat.cast_pos.mpr (List.prod_pos hps)).ne'
    have hN : (lengthAt 2 z : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [PrimeHistories.terminal_append]
    change (PrimeHistories.terminal (w z) (sourceRootNode (1/100) z) ps).gap -
      Real.log p / Real.log (w z) = _
    rw [ih hps, wordGap, wordGap, List.prod_append, List.prod_singleton, Nat.cast_mul,
      Real.log_div hN (mul_ne_zero hd hp₀), Real.log_div hN hd, Real.log_mul hd hp₀]
    ring

theorem input_tail : InputTail := by
  intro ε hε
  obtain ⟨L, B₀, W, _, _, _, htail⟩ :=
    ReferenceExponentialTail.uniform_reference_exponential_tail 2 (1/192) ε
      zero_lt_two (by norm_num) hε
  refine ⟨L, ?_⟩
  filter_upwards [actual_root_eventually (1/100), eventually_LargeAt 0,
    rootB_tendsto.eventually (eventually_ge_atTop B₀),
    tendsto_w_atTop.eventually (eventually_ge_atTop W),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1)]
    with z hdata hz hB hW hll
  intro F hF hgap
  have hw : 1 < w z := hz.one_lt_w
  have hwz : w z < z := by
    have ht : w z ≤ Real.log z :=
      div_le_self (Real.log_pos hz.one_lt).le
        (one_le_pow₀ (show 1 ≤ Real.log (Real.log z) from hll))
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hz.one_lt)]
  have hp : (w z) ^ B z = z := by
    rw [B, Real.rpow_def_of_pos (zero_lt_one.trans hw), mul_div_cancel₀ _ (Real.log_pos hw).ne',
      Real.exp_log (zero_lt_one.trans hz.one_lt)]
  obtain ⟨_, _, hcomp, hlo, hup, _, hcons⟩ := hdata
  let x := sourceRootNode (1/100) z
  have hpre : F ⊆ ReferenceAdmission.referencePrefixes (w z) (sourcePrimeSet (w z) z)
      x.side x.gap := by
    rw [History.prefixes_eq_O, root_gap_eq] at hF
    exact hF
  have hterm : ∀ ps ∈ F, (PrimeHistories.terminal (w z) x ps).gap = wordGap z ps := by
    intro ps hps
    refine terminal_gap hz.ref_pos ps ?_
    intro p hm
    have hmem := (History.mem_referencePrefixes.mp (hF hps)).2.1 p hm
    exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hmem).1).2.pos
  have he := htail L (B z) (w z) z le_rfl hB hW hwz hcomp x rfl hlo hup hcons
    rfl rfl hp F hpre fun ps hps => (hgap ps hps).trans_eq (hterm ps hps).symm
  refine le_trans (le_of_eq (congrArg (fun s => B z ^ 2 * s) ?_)) he
  refine Finset.sum_congr rfl fun ps hps => ?_
  rw [hterm ps hps]
  rfl

end PrimeCover.SieveTree.Interior
