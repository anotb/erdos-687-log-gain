/-
Copyright 2026 OpenAI and Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0

Adapted from Hoonseok Yoon's Upstream.Moving.corrected_stops and
OpenAI's Jacobsthal development at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb.
The parameters and local arithmetic comparison are unchanged. The
conclusion is uniform in an arbitrary mask of first-prime bins.
-/
module

public import IntervalSieve.GroupedKeys
public import Upstream.Moving

@[expose] public section

noncomputable section
namespace PrimeCover.Moving
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open scoped _root_.Erdos970
open _root_.Filter PrimeHistories SourceStopPredicate StoppedCountVertex
open StoppedCountAdapters StoppedVertexHistory StoppedTraceSets LargePrimeDeletion
open LogarithmicBinScale LogarithmicBinEndpoints LogarithmicBinLabels LogarithmicBinPartition
open ErdosInverseBoxHeight ErdosCorrectionLimit ErdosSourceReferenceMargin ErdosStoppedArithmetic

attribute [local instance] Classical.propDecidable

/-- Choose all parameters before deciding which entire first bins to retain. -/
theorem corrected_stops_masked (A : ℝ) (hA : 2 ≤ A) :
    ∃ eta0 : ℝ, 0 < eta0 ∧ eta0 ≤ 1/4 ∧ ∀ Cs : ℝ, 0 ≤ Cs →
      ∃ K : ℝ, 0 < K ∧ ∀ Clen : ℝ, 0 ≤ Clen → ∀ eta : ℝ, 0 ≤ eta → eta ≤ eta0 →
      ∀ xi : ℝ, ∀ hxi : 0 < xi, xi ≤ 1 → ∀ rho : ℝ, 1 < rho →
      ∀ᶠ top : ℝ in atTop, ∃ hw : 1 < sourceW top, ∃ htop : sourceW top < top,
      ∀ a : ℕ → ℕ, ∀ mask : Fin (binCount (sourceW top) top xi) → Bool,
      let w := sourceW top
      let B := sourceB top
      let Y := lengthAt A top
      let mu := (Y : ℝ)*SmallSieveFinite.smallEuler ⌊w⌋₊
      let z := sourceRootNode (1/100) top
      let P := sourcePrimeSet w top
      let v := rootVertex z ∅ P mu
      let stop := stopCandidate Y w Cs eta Clen B xi ((2*K)*(Real.log w)^2)
        (rho*(2*K)*(Real.log w)^2) (lower w top xi) (width w top xi)
        (label (zero_lt_one.trans hw) htop hxi) a z
      0 ≤ ∑ ps ∈ stopped w stop P.card v,
        if mask (label (zero_lt_one.trans hw) htop hxi (ps.headD 0)) then
          countSurvivors Y (cutoffPrimes ⌊w⌋₊) a (after w v ps) - referenceValue w (after w v ps)
        else 0 := by
  obtain ⟨eta0, heta0, heta01, P0, _hP0, hArithmetic⟩ := canonical_key_correction_nonnegative
  refine ⟨eta0, heta0, heta01, ?_⟩
  intro Cs hCs
  obtain ⟨K, hK, hArithmetic⟩ := hArithmetic Cs hCs
  refine ⟨K, hK, ?_⟩
  intro Clen hClen eta heta hetaU xi hxi hxi1 rho hrho
  have hKstop : 0 < 2*K := by positivity
  obtain ⟨W, _hW, hArithmetic⟩ := hArithmetic (2*rho) xi (by linarith) hxi
  have hGeometry := key_geometry A hA hClen hxi hxi1 hKstop (by linarith : 0 < rho) P0
  filter_upwards [hGeometry, rootW_tendsto.eventually_ge_atTop W] with top hGeometry hW
  dsimp only at hGeometry
  obtain ⟨hY, hw, htop, hGeometry⟩ := hGeometry
  refine ⟨hw, htop, ?_⟩
  intro a mask
  dsimp only
  let w := sourceW top
  let Y := lengthAt A top
  let mu := (Y : ℝ)*SmallSieveFinite.smallEuler ⌊w⌋₊
  let z := sourceRootNode (1/100) top
  let v := rootVertex z ∅ (sourcePrimeSet w top) mu
  refine first_bin_correction Y w top Cs eta Clen (sourceB top) xi
    ((2*K)*(Real.log w)^2) (rho*(2*K)*(Real.log w)^2) mu hw htop hxi hClen a z mask
    (fun ps => countSurvivors Y (cutoffPrimes ⌊w⌋₊) a (after w v ps) -
      referenceValue w (after w v ps)) ?_
  intro k hk
  obtain ⟨⟨d⟩, hPsize, hPl, hPu, hWidthLo, hWidthHi, hBand, hRef⟩ := hGeometry Cs eta a k hk
  have hPl' : Real.exp (K*(Real.log (sourceW top))^3) ≤ (k.tail.getLastD 0 : ℝ) := by
    simpa only [show (2*K)/2=K by ring] using hPl
  have hPu' : (k.tail.getLastD 0 : ℝ) ≤ Real.exp ((2*rho)*K*(Real.log (sourceW top))^3) := by
    convert hPu using 1
    congr 1
    ring
  apply hArithmetic (sourceW top) hW top hw htop (lengthAt A top) hY eta Clen (sourceB top)
    ((2*K)*(Real.log (sourceW top))^2) (rho*(2*K)*(Real.log (sourceW top))^2)
    ((lengthAt A top : ℝ)*SmallSieveFinite.smallEuler ⌊sourceW top⌋₊) heta hetaU a
    (sourceRootNode (1/100) top) k d hPsize hPl' hPu' hWidthLo hWidthHi
  · simpa only [ErdosCommonMInterval.lengthExponent, ErdosCommonMInterval.referenceLength] using hBand
  · exact hRef

end PrimeCover.Moving
