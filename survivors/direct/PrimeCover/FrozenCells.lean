/-
Copyright 2026 Hoonseok Yoon.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PrimeCover.FrozenBoxCut

@[expose] public section

/-! # Fixing the least prime in a full box

A large isolated prime never determines the last prime. The extra
coordinate needed in a cell label therefore depends only on q.
-/
noncomputable section
namespace PrimeCover.SieveTree.Frozen
open Finset Interior Boxes
open scoped Classical

variable {z ξ τ D : ℝ} {K p q : ℕ} {ps : List ℕ}

theorem last_bound {f : ℕ → ℕ} {N : ℕ} {v : Node} (hz : LargeAt K z)
    (hi : Included f z N v) (hp : p ∈ children (admission z) v)
    (hterm : residual z (child f v p) ≤ (K : ℝ) + 1) :
    (p : ℝ) ≤ w z ^ (K + 1) := by
  have hs := hi.safe hz
  have hm := children_subset (admission z) v hp
  have hpos := hs.prime_pos hz.one_lt_w hm
  have hr := residual_child f hz.ref_pos hs.prod_pos hpos
  have he : exponent z p ≤ residual z (child f v p) := by
    by_cases h : Even v.path.length
    · have hne : v.path ≠ [] := by
        intro hn
        cases hi with
        | base =>
          rw [residual_root] at hr
          linarith [hz.room, root_available_le hz hm]
        | step _ _ => simp [child] at hn
      linarith [hs.double hne h p hm]
    · have htest := (History.children_iff.mp hp).2
      simp only [History.childAdmitted, History.side, decide_eq_true_eq, h, false_or,
        max_le_iff] at htest
      linarith [htest.2]
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr hpos)
    (pow_pos (zero_lt_one.trans hz.one_lt_w) _)).mp
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  exact (div_le_iff₀ (Real.log_pos hz.one_lt_w)).mp (he.trans hterm)

theorem prime_mem (hp : p.Prime) (hall : ∀ q ∈ ps, q.Prime)
    (hd : p ∣ ps.prod) : p ∈ ps := by
  induction ps with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons q qs ih =>
    rcases hp.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
        (hall q (List.mem_cons_self ..))).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun r hr => hall r (List.mem_cons_of_mem _ hr)) h)

theorem least_last (hz : LargeAt K z) (h : ps ∈ admissible z)
    (hg : wordGap z ps ≤ (K : ℝ) + 1) :
    (∃ pre, ps = pre ++ [ps.prod.minFac]) ∧ (ps.prod.minFac : ℝ) ≤ w z ^ (K + 1) := by
  have hi := restore_included (fun _ => 0) 1 hz h
  have hn : ps ≠ [] := by
    intro he
    rw [he, wordGap, List.prod_nil, Nat.cast_one, div_one] at hg
    change initialGap z ≤ (K : ℝ) + 1 at hg
    have hB : 0 < B z := div_pos (Real.log_pos hz.one_lt) (Real.log_pos hz.one_lt_w)
    linarith [hz.room]
  let r := ps.getLast hn
  have he : ps = ps.dropLast ++ [r] := (List.dropLast_append_getLast hn).symm
  have hpr : ∀ s ∈ ps, s.Prime := fun s hs =>
    (Nat.mem_primesLE.mp (mem_sdiff.mp ((History.mem_referencePrefixes.mp h).2.1 s hs)).1).2
  have hp := hpr r (List.getLast_mem hn)
  have hd : r ∣ ps.prod := by
    have hprod := congrArg List.prod he
    rw [List.prod_append, List.prod_singleton] at hprod
    rw [hprod]
    exact dvd_mul_left _ _
  have hmf : ps.prod.minFac = r := by
    have h₁ := Nat.minFac_le_of_dvd hp.two_le hd
    have hne : ps.prod ≠ 1 := fun heq => hp.not_dvd_one (heq ▸ hd)
    have hm := prime_mem (Nat.minFac_prime hne) hpr (Nat.minFac_dvd _)
    have hs := (History.mem_referencePrefixes.mp h).1
    have hs' : (ps.dropLast ++ [r]).Pairwise (· > ·) := he ▸ hs
    have hm' : ps.prod.minFac ∈ ps.dropLast ++ [r] := by
      exact (congrArg (fun xs => ps.prod.minFac ∈ xs) he).mp hm
    rcases List.mem_append.mp hm' with hml | hmr
    · exact False.elim (h₁.not_gt ((List.pairwise_append.mp hs').2.2 _ hml r (by simp)))
    · exact List.mem_singleton.mp hmr
  rw [hmf]
  refine ⟨⟨ps.dropLast, he⟩, ?_⟩
  have hh : ∀ {v : Node}, Included (fun _ => 0) z 1 v → v.path = r :: ps.dropLast.reverse →
      residual z v ≤ (K : ℝ) + 1 → (r : ℝ) ≤ w z ^ (K + 1) := by
    intro v hv hx ht
    cases hv with
    | base => simp [root] at hx
    | @step y s hy hs =>
      have hsr : s = r := (List.cons.inj hx).1
      exact hsr ▸ last_bound hz hy hs ht
  apply hh hi
  · rw [restore_path]
    exact (congrArg List.reverse he).trans (by simp)
  · rwa [restore_gap]

theorem cofactor_last (hz : LargeAt K z) (h : ps ∈ admissible z)
    (hg : wordGap z ps ≤ (K : ℝ) + 1) (hp : p.Prime)
    (hbig : w z ^ (K + 1) < (p : ℝ)) (hprod : ps.prod = p * q) :
    (∃ pre, ps = pre ++ [q.minFac]) ∧ (q.minFac : ℝ) ≤ w z ^ (K + 1) := by
  obtain ⟨he, hb⟩ := least_last hz h hg
  have hlt : ps.prod.minFac < p := Nat.cast_lt.mp (hb.trans_lt hbig)
  have hm : ps.prod.minFac.Prime := Nat.minFac_prime (by
    intro h1
    apply hp.not_dvd_one
    rw [← h1, hprod]
    exact dvd_mul_right _ _)
  have hd := (Nat.minFac_dvd ps.prod).trans hprod.dvd
  have hq : ps.prod.minFac ∣ q :=
    (hm.dvd_mul.mp hd).resolve_left fun hd' =>
      hlt.ne ((Nat.prime_dvd_prime_iff_eq hm hp).mp hd')
  have hne : q ≠ 1 := fun h1 => hm.not_dvd_one (h1 ▸ hq)
  have heq : q.minFac = ps.prod.minFac := by
    refine le_antisymm (Nat.minFac_le_of_dvd hm.two_le hq)
      (Nat.minFac_le_of_dvd (Nat.minFac_prime hne).two_le ?_)
    rw [hprod]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _
  rw [heq]
  exact ⟨he, hb⟩

/-- The rectangular set of all isolated-prime and cofactor choices
in a single cell. -/
def productWords (P Q : Finset ℕ) (word : ℕ → ℕ → List ℕ) : Box :=
  (P ×ˢ Q).image fun pq => word pq.1 pq.2

theorem mem_productWords {P Q : Finset ℕ} {word : ℕ → ℕ → List ℕ} :
    ps ∈ productWords P Q word ↔ ∃ p ∈ P, ∃ q ∈ Q, word p q = ps := by
  simp only [productWords, mem_image, Prod.exists, mem_product]
  exact ⟨fun ⟨p, q, ⟨hp, hq⟩, he⟩ => ⟨p, hp, q, hq, he⟩,
    fun ⟨p, hp, q, hq, he⟩ => ⟨p, q, ⟨hp, hq⟩, he⟩⟩

theorem Cover.product_cell {ι : Type*} {G U : Box} {M : Finset ι} {box : ι → Box}
    {P Q : Finset ℕ} {word : ℕ → ℕ → List ℕ}
    (h : Cover z K τ D G M box) (hz : LargeAt K z) (hx : 0 ≤ ξ)
    (hu : U ∈ active z K G M box) (hnp : P.Nonempty) (hnq : Q.Nonempty)
    (hword : ∀ p ∈ P, ∀ q ∈ Q, word p q ∈ U ∧ (word p q).prod = p * q)
    (hp : ∀ p ∈ P, p.Prime ∧ w z ^ (K + 1) < (p : ℝ))
    (hP : ∀ p ∈ P, ∀ r ∈ P, (p : ℝ) ≤ (1 + ξ) * r)
    (hQ : ∀ q ∈ Q, ∀ r ∈ Q, (q : ℝ) ≤ (1 + ξ) * r)
    (hl : ∀ q ∈ Q, ∀ r ∈ Q, q.minFac = r.minFac) :
    Cell z ξ K (productWords P Q word) := by
  obtain ⟨p, hp₀⟩ := hnp
  obtain ⟨q, hq₀⟩ := hnq
  refine h.active_cell hu ?_ (show (productWords P Q word).Nonempty from
    ⟨_, mem_productWords.mpr ⟨p, hp₀, q, hq₀, rfl⟩⟩) ?_ ?_
  · intro ps hps
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_productWords.mp hps
    exact (hword i hi j hj).1
  · refine ⟨q.minFac, ?_⟩
    intro ps hps
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_productWords.mp hps
    obtain ⟨hw, hd⟩ := hword i hi j hj
    obtain ⟨ha, _, hg⟩ := h.active_range hu
    rw [hl q hq₀ j hj]
    exact (cofactor_last hz (ha hw) (hg _ hw).2 (hp i hi).1 (hp i hi).2 hd).1
  · intro ps hps qs hqs
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_productWords.mp hps
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_productWords.mp hqs
    rw [(hword i hi j hj).2, (hword r hr s hs).2, Nat.cast_mul, Nat.cast_mul]
    exact (mul_le_mul (hP i hi r hr) (hQ j hj s hs) (Nat.cast_nonneg _)
      (by positivity)).trans_eq (by ring)

/-- The harmonic and arithmetic rectangle obtained by isolating a bin.
All fields are independent of any stopping rule. -/
structure Rectangle (z ξ : ℝ) (K : ℕ) (U : Boxes.Box) (P Q : Finset ℕ)
    (word : ℕ → ℕ → List ℕ) : Prop where
  P_nonempty : P.Nonempty
  Q_nonempty : Q.Nonempty
  eq : U = productWords P Q word
  prod : ∀ p ∈ P, ∀ q ∈ Q, (word p q).prod = p * q
  inj : Set.InjOn (fun pq : ℕ × ℕ => word pq.1 pq.2) (↑(P ×ˢ Q) : Set (ℕ × ℕ))
  prime : ∀ p ∈ P, p.Prime
  squarefree : ∀ q ∈ Q, Squarefree q
  cell : ∀ q ∈ Q, ∃ F ⊆ Q, q ∈ F ∧ Cell z ξ K (productWords P F word)

end PrimeCover.SieveTree.Frozen
