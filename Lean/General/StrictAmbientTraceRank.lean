module

/- SPDX-License-Identifier: MIT -/
public import General.StrictAmbientTrace
public import General.StrictWeightedTraceShift
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace General.Strict

open PairSeat
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

noncomputable def loneSet (S : VS) : Finset V := by
  classical
  exact (asFiniteSet S).filter loneCoordinate

def leftEmb : PairIndex ell ↪ V := ⟨pairLeft,pairLeft_injective⟩
def rightEmb : PairIndex ell ↪ V := ⟨pairRight,pairRight_injective⟩

noncomputable def leftTraceSet (L : ArmTraces ell) : Finset V :=
  ((Finset.univ : Finset (Fin m)).sigma L).map leftEmb
noncomputable def rightTraceSet (R : ArmTraces ell) : Finset V :=
  ((Finset.univ : Finset (Fin m)).sigma R).map rightEmb

theorem mem_leftTraceSet {L : ArmTraces ell} {v : V} :
    v ∈ leftTraceSet L ↔ ∃ p : PairIndex ell, v = pairLeft p ∧ p.2 ∈ L p.1 := by
  rw [leftTraceSet,Finset.mem_map]
  simp only [Finset.mem_sigma,Finset.mem_univ,true_and,leftEmb,Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨p,h,he⟩ => ⟨p,he.symm,h⟩,fun ⟨p,he,h⟩ => ⟨p,h,he.symm⟩⟩

theorem mem_rightTraceSet {R : ArmTraces ell} {v : V} :
    v ∈ rightTraceSet R ↔ ∃ p : PairIndex ell, v = pairRight p ∧ p.2 ∈ R p.1 := by
  rw [rightTraceSet,Finset.mem_map]
  simp only [Finset.mem_sigma,Finset.mem_univ,true_and,rightEmb,Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨p,h,he⟩ => ⟨p,he.symm,h⟩,fun ⟨p,he,h⟩ => ⟨p,h,he.symm⟩⟩

theorem traceSet_asFiniteSet (S : VS) (L R : ArmTraces ell) :
    asFiniteSet (traceSet S L R) = leftTraceSet L ∪ rightTraceSet R ∪ loneSet S := by
  classical
  ext v
  simp only [mem_asFiniteSet,traceSet,ofPredicate_has,Finset.mem_union,mem_leftTraceSet,
    mem_rightTraceSet,loneSet,Finset.mem_filter]
  simp only [or_assoc,and_comm]

theorem traceSet_card (S : VS) (L R : ArmTraces ell) :
    card (traceSet S L R) = (∑ i, (L i).card) + (∑ i, (R i).card) + (loneSet S).card := by
  classical
  have hdLR : Disjoint (leftTraceSet L) (rightTraceSet R) := by
    apply Finset.disjoint_left.mpr
    intro v hL hR
    obtain ⟨p,rfl,_⟩ := mem_leftTraceSet.mp hL
    obtain ⟨q,hq,_⟩ := mem_rightTraceSet.mp hR
    exact cross_pair_left_right p q hq
  have hdLone : Disjoint (leftTraceSet L ∪ rightTraceSet R) (loneSet S) := by
    apply Finset.disjoint_left.mpr
    intro v hPair hLone
    have hl := (Finset.mem_filter.mp (show v ∈ (asFiniteSet S).filter loneCoordinate from hLone)).2
    rcases Finset.mem_union.mp hPair with hL|hR
    · obtain ⟨p,hp,_⟩ := mem_leftTraceSet.mp hL
      exact (hl p).1 hp
    · obtain ⟨p,hp,_⟩ := mem_rightTraceSet.mp hR
      exact (hl p).2 hp
  rw [← asFiniteSet_card,traceSet_asFiniteSet,Finset.card_union_of_disjoint hdLone,
    Finset.card_union_of_disjoint hdLR,leftTraceSet,rightTraceSet,Finset.card_map,Finset.card_map,
    Finset.card_sigma,Finset.card_sigma]

noncomputable def traceSetEmb (S : VS) (L : ArmTraces ell) : ArmTraces ell ↪ VS :=
  ⟨traceSet S L,fun a b h => by
    have hc := congrArg rightTrace h
    simpa only [rightTrace_traceSet] using hc⟩

noncomputable def fixedArmRanks (S : VS) (L : ArmTraces ell) (k : Fin m → ℕ) :
    Finset VS :=
  (Fintype.piFinset fun i => armCompletionLayer S L i (k i)).map (traceSetEmb S L)

theorem mem_fixedArmRanks (S : VS) (L : ArmTraces ell) (k : Fin m → ℕ)
    (hV : LoneCompatible S) (A : VS) :
    A ∈ fixedArmRanks S L k ↔ ordinaryShiftSequence Independent (spiderPairs ell) A ∧
      LoneAgrees A S ∧ leftTrace A = L ∧ ∀ i, (rightTrace A i).card = k i := by
  constructor
  · intro hm
    obtain ⟨R,hR,he⟩ := Finset.mem_map.mp hm
    change traceSet S L R = A at he
    subst A
    have hRspec := fun i => (mem_armCompletionLayer S L R i (k i)).mp
      (Fintype.mem_piFinset.mp hR i)
    refine ⟨(traceSet_shifted_iff S L R hV).mpr (fun i => (hRspec i).2),
      traceSet_lone _ _ _,leftTrace_traceSet _ _ _,fun i => ?_⟩
    rw [rightTrace_traceSet]
    exact (hRspec i).1
  · rintro ⟨hInd,hLone,hL,hk⟩
    have hR := ((actualShift_iff_admissible A).mp hInd).2
    have hR' : AdmissibleRight S L (rightTrace A) := by
      rw [← hL]
      simpa only [AdmissibleRight,armBoundary_congr hLone] using hR
    have hT : traceSet S L (rightTrace A) = A := by
      rw [← hL]
      exact traceSet_of_loneAgrees hLone
    exact Finset.mem_map.mpr ⟨rightTrace A,
      Fintype.mem_piFinset.mpr (fun i => (mem_armCompletionLayer S L _ i (k i)).mpr
        ⟨hk i,hR' i⟩),hT⟩

theorem fixedArmRanks_card (S : VS) (L : ArmTraces ell) (k : Fin m → ℕ) :
    (fixedArmRanks S L k).card = ∏ i, (armCompletionLayer S L i (k i)).card := by
  rw [fixedArmRanks,Finset.card_map,Fintype.card_piFinset]

theorem fixedArmRanks_rank {S A : VS} {L : ArmTraces ell} {k : Fin m → ℕ}
    (hA : A ∈ fixedArmRanks S L k) :
    card A = (∑ i, (L i).card) + (∑ i, k i) + (loneSet S).card := by
  obtain ⟨R,hR,he⟩ := Finset.mem_map.mp hA
  change traceSet S L R = A at he
  rw [← he,traceSet_card]
  have hK : ∀ i, (R i).card = k i := fun i => ((mem_armCompletionLayer S L R i (k i)).mp
    (Fintype.mem_piFinset.mp hR i)).1
  simp only [hK]

abbrev ArmRankVectors (ell : Fin m → ℕ) := (i : Fin m) → Fin (ell i / 2 + 1)

noncomputable def eligibleRankVectors (S : VS) (L : ArmTraces ell) (r : ℕ) :
    Finset (ArmRankVectors ell) := by
  classical
  exact Finset.univ.filter (fun k => (∑ i, (L i).card) + (∑ i, (k i).val) + (loneSet S).card = r)

noncomputable def fixedTraceRank (S : VS) (L : ArmTraces ell) (r : ℕ) : Finset VS := by
  classical
  exact (eligibleRankVectors S L r).biUnion (fun k => fixedArmRanks S L (fun i => (k i).val))

theorem mem_fixedTraceRank (S : VS) (L : ArmTraces ell) (r : ℕ)
    (hV : LoneCompatible S) (A : VS) :
    A ∈ fixedTraceRank S L r ↔
      ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell) A ∧
        LoneAgrees A S ∧ leftTrace A = L := by
  classical
  rw [fixedTraceRank,Finset.mem_biUnion,spiderShift_rank]
  constructor
  · rintro ⟨k,hk,hA⟩
    have hh := (mem_fixedArmRanks S L _ hV A).mp hA
    have hr := fixedArmRanks_rank hA
    have hk' := (Finset.mem_filter.mp hk).2
    exact ⟨⟨hh.1,hr.trans hk'⟩,hh.2.1,hh.2.2.1⟩
  · rintro ⟨⟨hI,hr⟩,hLone,hL⟩
    let k : ArmRankVectors ell := fun i =>
      ⟨(rightTrace A i).card, Nat.lt_succ_of_le (by simpa using
        (Finset.card_le_univ (s := rightTrace A i)))⟩
    have hA := (mem_fixedArmRanks S L (fun i => (k i).val) hV A).mpr
      ⟨hI,hLone,hL,fun _ => rfl⟩
    refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hA⟩
    exact (fixedArmRanks_rank hA).symm.trans hr

theorem fixedTraceRank_card (S : VS) (L : ArmTraces ell) (r : ℕ) (hV : LoneCompatible S) :
    (fixedTraceRank S L r).card =
      ∑ k ∈ eligibleRankVectors S L r, ∏ i, (armCompletionLayer S L i (k i).val).card := by
  classical
  rw [fixedTraceRank,Finset.card_biUnion]
  · simp only [fixedArmRanks_card]
  · intro j _ k _ hne
    apply Finset.disjoint_left.mpr
    intro A hj hk
    have hj' := (mem_fixedArmRanks S L _ hV A).mp hj
    have hk' := (mem_fixedArmRanks S L _ hV A).mp hk
    apply hne
    funext i
    exact Fin.ext ((hj'.2.2.2 i).symm.trans (hk'.2.2.2 i))

#print axioms traceSet_card
#print axioms mem_fixedTraceRank
#print axioms fixedTraceRank_card

end General.Strict
