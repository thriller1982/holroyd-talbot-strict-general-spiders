module

/- SPDX-License-Identifier: MIT -/
public import General.StrictOddTrace

@[expose] public section

namespace General.Strict

open PairSeat RunWords
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "VS" => VertexSet ell

noncomputable def flaggedArmLayer (L : ArmTraces ell) (bans : Fin m → Prop)
    (i : Fin m) (k : ℕ) : Finset (Finset (Fin (ell i/2))) := by
  classical
  exact if bans i then rightTraceTerminalLayer (L i) k else rightTraceLayer (L i) k

theorem mem_flaggedArmLayer (L R : ArmTraces ell) (bans : Fin m → Prop) (i : Fin m) (k : ℕ) :
    R i ∈ flaggedArmLayer L bans i k ↔
      (R i).card = k ∧ Disjoint (L i) (R i) ∧ RightSeparated (L i) (R i) ∧
        (bans i → ∀ a ∈ R i, ¬ LastGap (L i) a) := by
  classical
  unfold flaggedArmLayer
  split
  · simp [rightTraceTerminalLayer,rightTraceLayer,Finset.mem_powersetCard,and_assoc,‹bans i›]
  · simp [rightTraceLayer,Finset.mem_powersetCard,‹¬bans i›]

theorem flaggedArmLayer_card (L : ArmTraces ell) (bans : Fin m → Prop) (i : Fin m) (k : ℕ) :
    (flaggedArmLayer L bans i k).card =
      @ite ℕ (bans i) (Classical.propDecidable _)
        (PathRates.pathCoeff (ell i/2-(L i).card-1) k)
        (PathRates.pathCoeff (ell i/2-(L i).card) k) := by
  classical
  unfold flaggedArmLayer
  split
  · exact rightTraceTerminalLayer_card k
  · exact rightTraceLayer_card _ k

noncomputable def flaggedArmRanks (S : VS) (L : ArmTraces ell) (bans : Fin m → Prop)
    (k : ArmRankVectors ell) : Finset VS :=
  (Fintype.piFinset fun i => flaggedArmLayer L bans i (k i).val).map (traceSetEmb S L)

noncomputable def flaggedTraceRank (S : VS) (L : ArmTraces ell) (bans : Fin m → Prop)
    (r : ℕ) : Finset VS := by
  classical
  exact (eligibleRankVectors S L r).biUnion (flaggedArmRanks S L bans)

theorem flaggedArmRanks_mem (S : VS) (L : ArmTraces ell) (bans : Fin m → Prop)
    (k : ArmRankVectors ell) (A : VS) :
    A ∈ flaggedArmRanks S L bans k ↔
      LoneAgrees A S ∧ leftTrace A = L ∧
        ∀ i, (rightTrace A i).card = (k i).val ∧ Disjoint (L i) (rightTrace A i) ∧
          RightSeparated (L i) (rightTrace A i) ∧ (bans i → ∀ a ∈ rightTrace A i, ¬ LastGap (L i) a) := by
  constructor
  · intro hm
    obtain ⟨R,hR,he⟩ := Finset.mem_map.mp hm
    change traceSet S L R = A at he
    subst A
    refine ⟨traceSet_lone _ _ _,leftTrace_traceSet _ _ _,fun i => ?_⟩
    rw [rightTrace_traceSet]
    exact (mem_flaggedArmLayer _ _ _ _ _).mp (Fintype.mem_piFinset.mp hR i)
  · rintro ⟨hS,hL,hR⟩
    have hT : traceSet S L (rightTrace A) = A := by
      rw [← hL]
      exact traceSet_of_loneAgrees hS
    exact Finset.mem_map.mpr ⟨rightTrace A,Fintype.mem_piFinset.mpr
      (fun i => (mem_flaggedArmLayer _ _ _ _ _).mpr (hR i)),hT⟩

theorem flaggedTraceRank_mem (S : VS) (L : ArmTraces ell) (bans : Fin m → Prop)
    (r : ℕ) (A : VS) :
    A ∈ flaggedTraceRank S L bans r ↔
      card A = r ∧ LoneAgrees A S ∧ leftTrace A = L ∧
        ∀ i, Disjoint (L i) (rightTrace A i) ∧ RightSeparated (L i) (rightTrace A i) ∧
          (bans i → ∀ a ∈ rightTrace A i, ¬ LastGap (L i) a) := by
  classical
  rw [flaggedTraceRank,Finset.mem_biUnion]
  constructor
  · rintro ⟨k,hk,hA⟩
    obtain ⟨hl,ht,hR⟩ := (flaggedArmRanks_mem _ _ _ _ _).mp hA
    have hT : traceSet S L (rightTrace A) = A := by
      rw [← ht]
      exact traceSet_of_loneAgrees hl
    have hr : card A = r := by
      have hh := (Finset.mem_filter.mp hk).2
      rw [← hT,traceSet_card]
      simp only [fun i => (hR i).1]
      exact hh
    exact ⟨hr,hl,ht,fun i => (hR i).2⟩
  · rintro ⟨hr,hl,ht,hR⟩
    let k : ArmRankVectors ell := fun i =>
      ⟨(rightTrace A i).card,Nat.lt_succ_of_le (by simpa using
        (Finset.card_le_univ (s := rightTrace A i)))⟩
    refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
      (flaggedArmRanks_mem _ _ _ _ _).mpr ⟨hl,ht,fun i => ⟨rfl,hR i⟩⟩⟩
    have hT : traceSet S L (rightTrace A) = A := by
      rw [← ht]
      exact traceSet_of_loneAgrees hl
    rw [← hT,traceSet_card] at hr
    exact hr

theorem flaggedTraceRank_card (S : VS) (L : ArmTraces ell) (bans : Fin m → Prop) (r : ℕ) :
    (flaggedTraceRank S L bans r).card =
      ∑ k ∈ eligibleRankVectors S L r, ∏ i, (flaggedArmLayer L bans i (k i).val).card := by
  classical
  rw [flaggedTraceRank,Finset.card_biUnion]
  · simp only [flaggedArmRanks,Finset.card_map,Fintype.card_piFinset]
  · intro j _ k _ hne
    apply Finset.disjoint_left.mpr
    intro A hj hk
    have hj' := (flaggedArmRanks_mem S L bans j A).mp hj
    have hk' := (flaggedArmRanks_mem S L bans k A).mp hk
    apply hne
    funext i
    exact Fin.ext ((hj'.2.2 i).1.symm.trans (hk'.2.2 i).1)

theorem flaggedTraceRank_eq_fixed (S : VS) (L : ArmTraces ell) (r : ℕ) (hV : LoneCompatible S) :
    flaggedTraceRank S L (ArmBoundary S) r = fixedTraceRank S L r := by
  ext A
  rw [flaggedTraceRank_mem,mem_fixedTraceRank S L r hV,spiderShift_rank,
    actualShift_iff_admissible]
  constructor
  · rintro ⟨hr,hl,hL,hAd⟩
    refine ⟨⟨⟨(loneCompatible_congr hl).mpr hV,?_⟩,hr⟩,hl,hL⟩
    rw [hL]
    simpa only [AdmissibleRight,armBoundary_congr hl] using hAd
  · rintro ⟨⟨⟨_,hAd⟩,hr⟩,hl,hL⟩
    rw [hL] at hAd
    exact ⟨hr,hl,hL,by simpa only [AdmissibleRight,armBoundary_congr hl] using hAd⟩

/-- The actual old marks in a hub/single exchange that have a counterpart
    at the opposite mark. Membership and count both follow from one layer
    with the union of boundary bans. -/
theorem mem_commonMarkedRank (S : VS) (L : ArmTraces ell) (r : ℕ)
    (j : Fin m) (hj : ell j % 2 = 1)
    (hS : LoneCompatible S) (hT : LoneCompatible (exchange (terminalSingle j hj) .centre S))
    (A : VS) :
    A ∈ flaggedTraceRank S L
      (fun i => ArmBoundary S i ∨ ArmBoundary (exchange (terminalSingle j hj) .centre S) i) r ↔
      A ∈ fixedTraceRank S L r ∧
        exchange (terminalSingle j hj) .centre A ∈
          fixedTraceRank (exchange (terminalSingle j hj) .centre S) L r := by
  classical
  let T := exchange (terminalSingle j hj) .centre S
  let ex := exchange (terminalSingle j hj) .centre
  change _ ↔ A ∈ fixedTraceRank S L r ∧ ex A ∈ fixedTraceRank T L r
  rw [flaggedTraceRank_mem,mem_fixedTraceRank _ _ _ hS,mem_fixedTraceRank _ _ _ hT,
    spiderShift_rank,spiderShift_rank]
  have translate (hl : LoneAgrees A S) (ht : leftTrace A = L) :
      ex A = traceSet T L (rightTrace A) := by
    have hEq : traceSet S L (rightTrace A) = A := by
      rw [← ht]
      exact traceSet_of_loneAgrees hl
    have := congrArg ex hEq
    change ex (traceSet S L (rightTrace A)) = ex A at this
    unfold ex at this
    rw [centreOdd_exchange_traceSet] at this
    exact this.symm
  have unfoldS (hl : LoneAgrees A S) (ht : leftTrace A = L) :
      A = traceSet S L (rightTrace A) := by
    rw [← ht]
    exact (traceSet_of_loneAgrees hl).symm
  constructor
  · rintro ⟨hr,hl,ht,hB⟩
    have hEq := unfoldS hl ht
    have hEq' := translate hl ht
    have hBoth := (shiftedBoth_traceSet S T L (rightTrace A) hS hT).mpr hB
    have ha : ordinaryShiftSequence Independent (spiderPairs ell) A := hEq.symm ▸ hBoth.1
    have hb : ordinaryShiftSequence Independent (spiderPairs ell) (ex A) := hEq'.symm ▸ hBoth.2
    have hbRank : card (ex A) = r := (exchange_card _ _ A).trans hr
    exact ⟨⟨⟨ha,hr⟩,hl,ht⟩,⟨⟨hb,hbRank⟩,
      hEq'.symm ▸ traceSet_lone _ _ _,hEq'.symm ▸ leftTrace_traceSet _ _ _⟩⟩
  · rintro ⟨⟨⟨ha,hr⟩,hl,ht⟩,⟨⟨hb,_⟩,_,_⟩⟩
    refine ⟨hr,hl,ht,(shiftedBoth_traceSet S T L (rightTrace A) hS hT).mp ⟨?_,?_⟩⟩
    · exact unfoldS hl ht ▸ ha
    · exact translate hl ht ▸ hb

#print axioms flaggedTraceRank_mem
#print axioms flaggedTraceRank_card
#print axioms mem_commonMarkedRank

end General.Strict
