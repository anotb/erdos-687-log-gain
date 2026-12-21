/-
Copyright 2026 OpenAI and Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0

Adapted from OpenAI's Jacobsthal development, revision
fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. The corresponding modules are
Estimates.CandidateLengthBand, Estimates.CanonicalCorrectionSum,
Partitions.SourceCanonicalKeyGeometry and Paths.SourceStoppedCorrection.
The root of the reference process is unchanged. The counting length,
the mass, the stop predicate and all local survivor counts use lengthAt A.
-/
module

public import PrimeCover.FrozenWords
public import OAI.NumberTheory.Jacobsthal.Paths.SourceStoppedCorrection

@[expose] public section

/-! # The mean correction at the shorter length

Instead of bounding the shift by 2, we require 200 times its size plus 1
to lie below the lower end of the moving stop window. This holds eventually
for every fixed A, with one and the same choice of the window parameters.
The local estimate for all aligned primes is then applied at the actual
counting length. No pointwise lower bound at a single stop is used.
-/
noncomputable section
namespace PrimeCover.Moving
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open scoped _root_.Erdos970
open Filter

open FinitePathGeometry PrimeHistories SourceStopPredicate SourceStopWindow PrimeProductLogCoordinates
open StopLengthBandGeometry MarkedPrefixTools LogarithmicBinScale LogarithmicBinEndpoints
open LogarithmicBinLabels LogarithmicBinPartition
open ErdosPrimeInputs.HarmonicPrimeMeasure

theorem shifted_band {r b alpha : ℝ} (hb : 400 ≤ b)
    (hshift : 200 * (2 - alpha) ≤ b) (hpos : alpha ≤ 2)
    (hlo : 204/100 ≤ r/b) (hhi : r/b ≤ 218/100) :
    2035/1000 ≤ r/b+(alpha-2)/b ∧ r/b+(alpha-2)/b ≤ 218/100 := by
  have hbp : 0 < b := by linarith
  have h1 : -(1/200:ℝ) ≤ (alpha-2)/b := (le_div_iff₀ hbp).mpr (by linarith)
  have h2 : (alpha-2)/b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hbp.le
  constructor <;> linarith

theorem whole_bin_shifted (Y : ℕ) (hY : 0 < Y)
    {w top Cs eta Clen B xi b₀ b₁ alpha : ℝ}
    (hw : 1 < w) (htop : w < top) (hxi : 0 < xi) (hxi1 : xi ≤ 1)
    (hC : 0 ≤ Clen) (hcomp : Real.log B ≤ 2*Real.log w) (hlogw : 1 ≤ Real.log w)
    (hb₀ : 401 ≤ b₀) (ha0 : 200 * (2-alpha) + 1 ≤ b₀) (ha1 : alpha ≤ 2)
    (hsmall : 2*Clen*xi+(218/100)*(xi/Real.log w) ≤ (2/100)*b₀)
    (residue : ℕ → ℕ) (z : Node)
    (hroot : z.gap=Real.log (Y:ℝ)/Real.log w-alpha+2) (ps : List ℕ)
    (hc : stopCandidate Y w Cs eta Clen B xi b₀ b₁ (lower w top xi) (width w top xi)
      (label (zero_lt_one.trans hw) htop hxi) residue z ps)
    (p₀ q : ℕ) (hq : 0 < q) (hprod : ps.prod=p₀*q)
    {R zeta : ℝ} (hR : 0 < R) (hzeta : 0 ≤ zeta) (hzeta1 : zeta ≤ 1)
    (hp₀ : R ≤ (p₀:ℝ) ∧ (p₀:ℝ) ≤ (1+zeta)*R)
    (p : ℝ) (hp : R ≤ p ∧ p ≤ (1+zeta)*R) :
    203/100 ≤ Real.log ((Y:ℝ)/(p*(q:ℝ)))/Real.log (ps.getLastD 0:ℝ) ∧
      Real.log ((Y:ℝ)/(p*(q:ℝ)))/Real.log (ps.getLastD 0:ℝ) ≤ 219/100 := by
  have hwindow := candidate_actual_window Y hw htop hxi hC hcomp hsmall residue z ps hc
  have hsource := candidate_source_primes Y hw htop hxi residue z ps hc
  have hpos : ∀ p ∈ ps,0 < p := fun p hp => ((mem_sourcePrimeSet (zero_lt_one.trans hw) htop p).mp (hsource p hp)).1.pos
  have hlast : ps.getLastD 0 ∈ ps := by
    have he : ps.getLastD 0=ps.getLast hc.1 := by
      conv_lhs => rw [← List.dropLast_append_getLast hc.1]
      exact List.getLastD_concat
    rw [he]
    exact List.getLast_mem hc.1
  have hprime := (mem_sourcePrimeSet (zero_lt_one.trans hw) htop _).mp (hsource _ hlast)
  have hP : 1 < ps.getLastD 0 := hprime.1.one_lt
  have hstep : xi/Real.log w ≤ 1 := (div_le_self hxi.le hlogw).trans hxi1
  have hb : 400 ≤ (terminal w z ps).cutoff := by linarith [hwindow.1]
  have hlogP : 200 ≤ Real.log (ps.getLastD 0:ℝ) := by
    have he : Real.log (ps.getLastD 0:ℝ)=(terminal w z ps).cutoff*Real.log w := by
      rw [terminal_lastD w z ps hc.1,primeExponent,div_mul_cancel₀ _ (Real.log_pos hw).ne']
    rw [he]
    nlinarith
  have hid := source_length_exponent_identity hw Y (ps.getLastD 0) hY hP z hroot ps hpos
  rw [← terminal_lastD w z ps hc.1] at hid
  have hband : 2035/1000 ≤ Real.log ((Y:ℝ)/(ps.prod:ℝ))/Real.log (ps.getLastD 0:ℝ) ∧
      Real.log ((Y:ℝ)/(ps.prod:ℝ))/Real.log (ps.getLastD 0:ℝ) ≤ 218/100 := by
    rw [hid]
    exact shifted_band hb (by linarith [hwindow.1]) ha1 hwindow.2.2.1 hwindow.2.2.2
  have he₀ : Real.log ((Y:ℝ)/((p₀:ℝ)*(q:ℝ)))/Real.log (ps.getLastD 0:ℝ)=
      Real.log ((Y:ℝ)/(ps.prod:ℝ))/Real.log (ps.getLastD 0:ℝ) := by rw [hprod,Nat.cast_mul]
  exact whole_bin_length_band (by exact_mod_cast hY) (by exact_mod_cast hq) hR hzeta hzeta1 hp hp₀ hlogP he₀ hband

open _root_.Filter _root_.Erdos970.Filter FinitePathGeometry PrimeHistories PrimeBinMembership SourceStopPredicate
open LogarithmicBinScale LogarithmicBinEndpoints LogarithmicBinLabels LogarithmicBinPartition
open MovingStopBandParameters CandidateTerminalGeometry CandidateLengthBand

theorem moving_J_shifted {Clen xi K : ℝ} (hC : 0 ≤ Clen)
    (hxi : 0 < xi) (hxi1 : xi ≤ 1) (hK : 0 < K) :
    ∀ᶠ w : ℝ in atTop,∃ hw : 1 < w,∀ top : ℝ,∀ htop : w < top,
      ∀ B : ℝ,Real.log B ≤ 2*Real.log w → ∀ Y : ℕ,0 < Y →
      ∀ alpha Cs eta b₁ : ℝ,200 * (2-alpha) + 1 ≤ K*(Real.log w)^2 → alpha ≤ 2 →
      ∀ (residue : ℕ → ℕ) (z : Node),z.gap=Real.log (Y:ℝ)/Real.log w-alpha+2 →
      ∀ ps : List ℕ,
      stopCandidate Y w Cs eta Clen B xi (K*(Real.log w)^2) b₁ (lower w top xi) (width w top xi)
        (label (zero_lt_one.trans hw) htop hxi) residue z ps →
      ∀ p₀ q : ℕ,0 < q → ps.prod=p₀*q → ∀ R zeta : ℝ,0 < R → 0 ≤ zeta → zeta ≤ 1 →
      R ≤ (p₀:ℝ) → (p₀:ℝ) ≤ (1+zeta)*R → ∀ p : ℝ,R ≤ p → p ≤ (1+zeta)*R →
      Real.exp ((K/2)*(Real.log w)^3) ≤ (ps.getLastD 0:ℝ) ∧
        203/100 ≤ Real.log ((Y:ℝ)/(p*(q:ℝ)))/Real.log (ps.getLastD 0:ℝ) ∧
        Real.log ((Y:ℝ)/(p*(q:ℝ)))/Real.log (ps.getLastD 0:ℝ) ≤ 219/100 := by
  filter_upwards [moving_stop_band_conditions Clen xi hxi.le hK] with w hcond
  obtain ⟨hw,hlog,hb₀,hsmall,hhalf⟩ := hcond
  refine ⟨hw,?_⟩
  intro top htop B hcomp Y hY alpha Cs eta b₁ ha0 ha1 residue z hroot ps hc p₀ q hq hprod R zeta hR hzeta hzeta1 hp₀lo hp₀hi p hplo hphi
  have hBand := whole_bin_shifted Y hY hw htop hxi hxi1 hC hcomp hlog hb₀ ha0 ha1 hsmall
    residue z hroot ps hc p₀ q hq hprod hR hzeta hzeta1 ⟨hp₀lo,hp₀hi⟩ p ⟨hplo,hphi⟩
  have hP := (candidate_moving_last_prime_lower Y hw htop hxi hC hcomp hsmall hhalf residue z ps hc).1
  exact ⟨hP,hBand⟩

open _root_.Filter _root_.Erdos970.Filter FinitePathGeometry PrimeHistories CanonicalStopKey CanonicalKeyWitness CanonicalKeyReplacement
open SourceStopPredicate TagBelowStopWindow MovingCandidateBands
open LogarithmicBinScale LogarithmicBinEndpoints LogarithmicBinLabels LogarithmicBinPartition
open ErdosInversePrimeBin
open scoped Topology

open CanonicalKeyBands
theorem key_bands_shifted {Clen xi Kstop rho : ℝ} (hC : 0 ≤ Clen)
    (hxi : 0 < xi) (hxi1 : xi ≤ 1) (hK : 0 < Kstop) (_hrho : 0 < rho) :
    ∀ᶠ w : ℝ in atTop,∃ hw : 1 < w,∀ top : ℝ,∀ htop : w < top,
      ∀ B : ℝ,Real.log B ≤ 2*Real.log w → ∀ Y : ℕ,0 < Y →
      ∀ aStar Cs eta mu : ℝ,200 * (2-aStar) + 1 ≤ Kstop*(Real.log w)^2 → aStar ≤ 2 → ∀ (a : ℕ → ℕ) (z : Node),
      z.gap=Real.log (Y:ℝ)/Real.log w-aStar+2 →
      ∀ k : Key (binCount w top xi),
      ∀ _d : Witness hw htop hxi Y Cs eta Clen B (Kstop*(Real.log w)^2) (rho*Kstop*(Real.log w)^2) mu a z k,
      Real.exp ((Kstop/2)*(Real.log w)^3) ≤ (k.tail.getLastD 0:ℝ) ∧
      (k.tail.getLastD 0:ℝ) ≤ Real.exp (rho*Kstop*(Real.log w)^3) ∧
      ∀ p∈Set.Icc (lower w top xi k.tag.bin) ((1+width w top xi k.tag.bin)*lower w top xi k.tag.bin),
        203/100 ≤ Real.log ((Y:ℝ)/(p*(k.pre.prod*k.tail.prod:ℕ)))/Real.log (k.tail.getLastD 0:ℝ) ∧
        Real.log ((Y:ℝ)/(p*(k.pre.prod*k.tail.prod:ℕ)))/Real.log (k.tail.getLastD 0:ℝ) ≤ 219/100 := by
  filter_upwards [moving_J_shifted hC hxi hxi1 hK,moving_candidate_node_window hC hxi hxi1 hK]
    with w hBand hNode
  obtain ⟨hw,hBand⟩ := hBand
  obtain ⟨_hwN,hNode⟩ := hNode
  refine ⟨hw,?_⟩
  intro top htop B hcomp Y hY aStar Cs eta mu ha0 ha1 a z hroot k d
  have hR : 0 < lower w top xi k.tag.bin := endpoint_pos (zero_lt_one.trans hw) k.tag.bin.1
  have htheta : 0 < width w top xi k.tag.bin := effectiveWidth_pos (zero_lt_one.trans hw) htop hxi
  have htheta1 : width w top xi k.tag.bin ≤ 1 :=
    (effectiveWidth_le (zero_lt_one.trans hw) htop hxi).trans hxi1
  have hp₀ := (mem_primeBin hR.le htheta.le d.p₀).mp d.prime_bin
  have hq := fixed_cofactor_pos hw htop hxi d
  have hprod := replacement_product k.pre k.tail d.p₀
  have hLast := last_fixed_tail k.pre k.tail d.p₀ d.tail_nonempty
  have hJ (p : ℝ) (hpL : lower w top xi k.tag.bin ≤ p)
      (hpU : p ≤ (1+width w top xi k.tag.bin)*lower w top xi k.tag.bin) :=
    hBand top htop B hcomp Y hY aStar Cs eta (rho*Kstop*(Real.log w)^2) ha0 ha1 a z hroot
      (k.pre++d.p₀::k.tail) d.candidate d.p₀ (k.pre.prod*k.tail.prod) hq hprod
      (lower w top xi k.tag.bin) (width w top xi k.tag.bin) hR htheta.le htheta1 hp₀.2.1.le hp₀.2.2 p hpL hpU
  have hJU : lower w top xi k.tag.bin ≤ (1+width w top xi k.tag.bin)*lower w top xi k.tag.bin := by nlinarith
  have hJR := hJ (lower w top xi k.tag.bin) (le_refl _) hJU
  rw [hLast] at hJR
  obtain ⟨_hlo,hcut,_hrlo,_hrhi,_hcons,_hclosed,_hPlo,hpower⟩ :=
    hNode top htop B hcomp Y Cs eta (rho*Kstop*(Real.log w)^2) a z (k.pre++d.p₀::k.tail) d.candidate
  rw [hLast] at hpower
  have hUpper : (k.tail.getLastD 0:ℝ) ≤ Real.exp (rho*Kstop*(Real.log w)^3) := by
    calc
      _ = w^(terminal w z (k.pre++d.p₀::k.tail)).cutoff := hpower.symm
      _ ≤ w^(rho*Kstop*(Real.log w)^2) := Real.rpow_le_rpow_of_exponent_le hw.le hcut
      _ = _ := by rw [Real.rpow_def_of_pos (zero_lt_one.trans hw)]; congr 1; ring
  refine ⟨hJR.1,hUpper,?_⟩
  intro p hp
  have hh := (hJ p hp.1 hp.2).2
  rwa [hLast] at hh

open _root_.Filter PrimeHistories CanonicalStopKey CanonicalStopPartition CanonicalKeyWitness
open CanonicalKeyBands CanonicalKeyReference SourceRootReference
open StoppedCountVertex StoppedVertexHistory StoppedCountAdapters StoppedTraceSets
open LogarithmicBinScale LogarithmicBinEndpoints LogarithmicBinLabels LogarithmicBinPartition
open ErdosInversePrimeBin ErdosInverseAlignment ErdosPrimeInputs.MertensStrong
open ErdosInverseBoxHeight ErdosCorrectionLimit ErdosSourceReferenceMargin
open scoped Topology

attribute [local instance] Classical.propDecidable

open MarkedSourceSmallness

theorem key_geometry (A : ℝ) (hA : 2 ≤ A) {Clen xi Kstop rho : ℝ} (hC : 0 ≤ Clen)
    (hxi : 0 < xi) (hxi1 : xi ≤ 1) (hK : 0 < Kstop) (hrho : 0 < rho) (P0 : ℕ) :
    ∀ᶠ top : ℝ in atTop,
      let w := sourceW top
      let B := sourceB top
      let Y := lengthAt A top
      let z := sourceRootNode (1/100) top
      let mu := (Y:ℝ)*SmallSieveFinite.smallEuler ⌊w⌋₊
      0 < Y ∧ ∃ hw : 1 < w,∃ htop : w < top,∀ Cs eta : ℝ,∀ a : ℕ → ℕ,
      ∀ k∈keys Y w top Cs eta Clen B xi (Kstop*(Real.log w)^2) (rho*Kstop*(Real.log w)^2)
        mu hw htop hxi a z,
      Nonempty (Witness hw htop hxi Y Cs eta Clen B (Kstop*(Real.log w)^2)
        (rho*Kstop*(Real.log w)^2) mu a z k) ∧
      P0 ≤ k.tail.getLastD 0 ∧
      Real.exp ((Kstop/2)*(Real.log w)^3) ≤ (k.tail.getLastD 0:ℝ) ∧
      (k.tail.getLastD 0:ℝ) ≤ Real.exp (rho*Kstop*(Real.log w)^3) ∧
      xi/4 ≤ width w top xi k.tag.bin ∧ width w top xi k.tag.bin ≤ 1 ∧
      (∀ p∈Set.Icc (lower w top xi k.tag.bin) ((1+width w top xi k.tag.bin)*lower w top xi k.tag.bin),
        203/100 ≤ Real.log ((Y:ℝ)/(p*(k.pre.prod*k.tail.prod:ℕ)))/Real.log (k.tail.getLastD 0:ℝ) ∧
        Real.log ((Y:ℝ)/(p*(k.pre.prod*k.tail.prod:ℕ)))/Real.log (k.tail.getLastD 0:ℝ) ≤ 219/100) ∧
      (∀ p∈(primeBin (lower w top xi k.tag.bin) (width w top xi k.tag.bin)).filter
          (aligns (SourceStopPredicate.sourceClass a) k.tag.rational),
        referenceValue w (after w (rootVertex z ∅ (sourcePrimeSet w top) mu) (k.pre++p::k.tail))
          ≤ (33/100)*primeProduct (k.tail.getLastD 0:ℝ)*
            ((Y:ℝ)/((p:ℝ)*(k.pre.prod*k.tail.prod:ℕ)))) := by
  filter_upwards [source_root_eventually_data,ErdosCofactorChoices.source_span_geometry,
    rootW_tendsto.eventually (key_bands_shifted hC hxi hxi1 hK hrho),
    rootW_tendsto.eventually (moving_key_reference hC hxi hxi1 hK hrho),
    rootW_tendsto.eventually (TagBelowStopWindow.moving_window_below_search rho Kstop hrho hK),
    rootW_tendsto.eventually_ge_atTop (P0:ℝ),
    rootW_tendsto.eventually (moving_compact_gap_small (6*(200*A+1)) hK),
    SieveTree.eventually_shift_le A, SieveTree.eventually_LargeAt 0,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with top hData hSpan hBands hRef hWindow hP0 hwide hA0 hlarge hlog
  dsimp only
  obtain ⟨_hY,_hB,hw,htop,hcomp,_hrlo,_hrhi,_hcons,_hpower⟩ := hData
  obtain ⟨_hwB,hBands⟩ := hBands
  obtain ⟨_hwR,hRef⟩ := hRef
  have hY := hA0.1
  have hα : 200 * (2 - (2 - SieveTree.shift A top)) + 1 ≤
      Kstop*(Real.log (sourceW top))^2 := by linarith [hA0.2]
  have hα' : 2 - SieveTree.shift A top ≤ 2 :=
    sub_le_self _ (SieveTree.Frozen.shift_nonneg hlarge hA hlog hY)
  have hgap : (sourceRootNode (1/100) top).gap =
      Real.log (lengthAt A top : ℝ)/Real.log (sourceW top) -
        (2 - SieveTree.shift A top) + 2 := by
    change Real.log (⌊top ^ 2 / (Real.log top) ^ 2⌋₊ : ℝ) / Real.log (w top) -
      1 / 100 + 2 = Real.log (lengthAt A top : ℝ)/Real.log (w top) -
        (2 - SieveTree.shift A top) + 2
    rw [← SieveTree.root_gap_eq, SieveTree.initialGap, SieveTree.shift,
      Real.log_div (Nat.cast_pos.mpr hlarge.ref_pos).ne' (Nat.cast_pos.mpr hY).ne']
    ring
  refine ⟨hY,hw,htop,?_⟩
  intro Cs eta a k hk
  obtain ⟨d⟩ := key_witness_exists hw htop hxi (lengthAt A top) Cs eta Clen (sourceB top)
    (Kstop*(Real.log (sourceW top))^2) (rho*Kstop*(Real.log (sourceW top))^2)
    ((lengthAt A top:ℝ)*SmallSieveFinite.smallEuler ⌊sourceW top⌋₊) a
    (sourceRootNode (1/100) top) hWindow k hk
  have hBand := hBands top htop (sourceB top) hcomp (lengthAt A top) hY (2 - SieveTree.shift A top) Cs eta
    ((lengthAt A top:ℝ)*SmallSieveFinite.smallEuler ⌊sourceW top⌋₊) hα hα'
    a (sourceRootNode (1/100) top) hgap k d
  have hTail : k.tail.getLastD 0∈k.tail := by
    have he : k.tail.getLastD 0=k.tail.getLast d.tail_nonempty := by
      conv_lhs => rw [← List.dropLast_append_getLast d.tail_nonempty]
      exact List.getLastD_concat
    rw [he]
    exact List.getLast_mem d.tail_nonempty
  have hPsource := (mem_sourcePrimeSet (zero_lt_one.trans hw) htop (k.tail.getLastD 0)).mp
    (d.source _ (by simp only [List.mem_append,List.mem_cons]; exact Or.inr (Or.inr hTail)))
  have hPsize : P0 ≤ k.tail.getLastD 0 := by exact_mod_cast hP0.trans hPsource.2.1.le
  refine ⟨⟨d⟩,hPsize,hBand.1,hBand.2.1,?_,?_,hBand.2.2,?_⟩
  · exact effectiveWidth_ge_quarter (zero_lt_one.trans hw) htop hxi hxi1 (hSpan.2.2 xi hxi hxi1)
  · exact (effectiveWidth_le (zero_lt_one.trans hw) htop hxi).trans hxi1
  · intro p hp
    exact hRef top htop (sourceB top) hcomp (lengthAt A top) Cs eta a (sourceRootNode (1/100) top) k d
      p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2

open _root_.Filter NumberTheoryLean NumberTheoryLean.PrimeHistories
  NumberTheoryLean.SourceCanonicalKeyGeometry NumberTheoryLean.CanonicalStopPartition
  NumberTheoryLean.SourceStopPredicate NumberTheoryLean.StoppedCountVertex
  NumberTheoryLean.StoppedCountAdapters NumberTheoryLean.StoppedVertexHistory
  NumberTheoryLean.StoppedTraceSets NumberTheoryLean.LogarithmicBinEndpoints
  NumberTheoryLean.LogarithmicBinLabels NumberTheoryLean.LogarithmicBinPartition
  NumberTheoryLean.LargePrimeDeletion
  ErdosInverseBoxHeight ErdosCorrectionLimit ErdosSourceReferenceMargin ErdosStoppedArithmetic

attribute [local instance] Classical.propDecidable

theorem corrected_stops (A : ℝ) (hA : 2 ≤ A) :
    ∃ eta0 : ℝ,0 < eta0 ∧ eta0 ≤ 1/4 ∧ ∀ Cs : ℝ,0 ≤ Cs →
      ∃ K : ℝ,0 < K ∧ ∀ Clen : ℝ,0 ≤ Clen → ∀ eta : ℝ,0 ≤ eta → eta ≤ eta0 →
      ∀ xi : ℝ,∀ hxi : 0 < xi,xi ≤ 1 → ∀ rho : ℝ,1 < rho →
      ∀ᶠ top : ℝ in atTop,∃ hw : 1 < sourceW top,∃ htop : sourceW top < top,
      ∀ a : ℕ → ℕ,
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
        (countSurvivors Y (cutoffPrimes ⌊w⌋₊) a (after w v ps)-referenceValue w (after w v ps)) := by
  obtain ⟨eta0,heta0,heta01,P0,_hP0,hArithmetic⟩ := canonical_key_correction_nonnegative
  refine ⟨eta0,heta0,heta01,?_⟩
  intro Cs hCs
  obtain ⟨K,hK,hArithmetic⟩ := hArithmetic Cs hCs
  refine ⟨K,hK,?_⟩
  intro Clen hClen eta heta hetaU xi hxi hxi1 rho hrho
  have hKstop : 0 < 2*K := by positivity
  obtain ⟨W,_hW,hArithmetic⟩ := hArithmetic (2*rho) xi (by linarith) hxi
  have hGeometry := key_geometry A hA hClen hxi hxi1 hKstop (by linarith : 0 < rho) P0
  filter_upwards [hGeometry,rootW_tendsto.eventually_ge_atTop W] with top hGeometry hW
  dsimp only at hGeometry
  obtain ⟨hY,hw,htop,hGeometry⟩ := hGeometry
  refine ⟨hw,htop,?_⟩
  intro a
  dsimp only
  apply stopped_correction_of_key_signs (lengthAt A top) (sourceW top) top Cs eta Clen
    (sourceB top) xi ((2*K)*(Real.log (sourceW top))^2) (rho*(2*K)*(Real.log (sourceW top))^2)
    ((lengthAt A top : ℝ)*SmallSieveFinite.smallEuler ⌊sourceW top⌋₊) hw htop hxi hClen a
    (sourceRootNode (1/100) top)
  intro k hk
  obtain ⟨⟨d⟩,hPsize,hPl,hPu,hWidthLo,hWidthHi,hBand,hRef⟩ := hGeometry Cs eta a k hk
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
  · simpa only [ErdosCommonMInterval.lengthExponent,ErdosCommonMInterval.referenceLength] using hBand
  · exact hRef

end PrimeCover.Moving
