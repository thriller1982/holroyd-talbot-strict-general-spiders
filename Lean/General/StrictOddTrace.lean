module

/- SPDX-License-Identifier: MIT -/
public import General.StrictAmbientTraceRank

@[expose] public section

namespace General.Strict

open PairSeat
open RunWords

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

theorem exchangeLone_traceSet (S : VS) (L R : ArmTraces ell) {u v : V}
    (huv : u ≠ v) (hu : loneCoordinate u) (hv : loneCoordinate v) :
    exchange u v (traceSet S L R) = traceSet (exchange u v S) L R := by
  classical
  apply vertexSet_ext
  intro x
  by_cases hul : x = u
  · subst x
    rw [exchange_has_left,traceSet_lone _ _ _ _ hu,exchange_has_left,traceSet_lone _ _ _ _ hv]
  by_cases hvl : x = v
  · subst x
    rw [exchange_has_right huv,traceSet_lone _ _ _ _ hv,exchange_has_right huv,traceSet_lone _ _ _ _ hu]
  rw [exchange_has_of_ne hul hvl]
  simp only [traceSet,ofPredicate_has,exchange_has_of_ne hul hvl]

theorem terminalSingle_ne_centre (j : Fin m) (hj : ell j % 2 = 1) :
    terminalSingle j hj ≠ (.centre : V) := by
  intro h
  cases h

theorem centreOdd_exchange_traceSet (S : VS) (L R : ArmTraces ell)
    (j : Fin m) (hj : ell j % 2 = 1) :
    exchange (terminalSingle j hj) .centre (traceSet S L R) =
      traceSet (exchange (terminalSingle j hj) .centre S) L R :=
  exchangeLone_traceSet S L R (terminalSingle_ne_centre j hj)
    (terminalSingle_lone j hj) centre_lone

/-- Count constraints of a common tail amount to selecting the more
    restrictive of the two flags independently on each arm. -/
theorem admissibleRight_both (S T : VS) (L R : ArmTraces ell) :
    AdmissibleRight S L R ∧ AdmissibleRight T L R ↔
      ∀ i, Disjoint (L i) (R i) ∧ RightSeparated (L i) (R i) ∧
        (ArmBoundary S i ∨ ArmBoundary T i → ∀ a ∈ R i, ¬ LastGap (L i) a) := by
  constructor
  · rintro ⟨hs,ht⟩ i
    exact ⟨(hs i).1,(hs i).2.1,fun h => h.elim (hs i).2.2 (ht i).2.2⟩
  · intro h
    exact ⟨fun i => ⟨(h i).1,(h i).2.1,fun b => (h i).2.2 (Or.inl b)⟩,
      fun i => ⟨(h i).1,(h i).2.1,fun b => (h i).2.2 (Or.inr b)⟩⟩

theorem shiftedBoth_traceSet (S T : VS) (L R : ArmTraces ell)
    (hs : LoneCompatible S) (ht : LoneCompatible T) :
    (ordinaryShiftSequence Independent (spiderPairs ell) (traceSet S L R) ∧
      ordinaryShiftSequence Independent (spiderPairs ell) (traceSet T L R)) ↔
      ∀ i, Disjoint (L i) (R i) ∧ RightSeparated (L i) (R i) ∧
        (ArmBoundary S i ∨ ArmBoundary T i → ∀ a ∈ R i, ¬ LastGap (L i) a) := by
  rw [traceSet_shifted_iff _ _ _ hs,traceSet_shifted_iff _ _ _ ht,admissibleRight_both]

#print axioms centreOdd_exchange_traceSet
#print axioms shiftedBoth_traceSet

end General.Strict
