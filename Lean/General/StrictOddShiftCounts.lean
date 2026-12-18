module

/- SPDX-License-Identifier: MIT -/
public import General.StrictFlaggedTraceCounts

@[expose] public section

namespace General.Strict

open PairSeat
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell
noncomputable local instance : DecidableEq VS := Classical.decEq _

noncomputable def exchangeEmb {u v : V} (h : u ≠ v) : VS ↪ VS :=
  ⟨exchange u v,fun A B e => by
    have hh := congrArg (exchange u v) e
    simpa only [exchange_exchange h] using hh⟩

theorem mem_map_exchangeEmb {u v : V} (h : u ≠ v) (F : Finset VS) (A : VS) :
    A ∈ F.map (exchangeEmb h) ↔ exchange u v A ∈ F := by
  constructor
  · intro hm
    obtain ⟨B,hB,rfl⟩ := Finset.mem_map.mp hm
    exact (exchange_exchange h B).symm ▸ hB
  · intro hA
    exact Finset.mem_map.mpr ⟨_,hA,exchange_exchange h A⟩

theorem leftTrace_exchangeLone (A : VS) {u v : V} (hu : loneCoordinate u) (hv : loneCoordinate v) :
    leftTrace (exchange u v A) = leftTrace A := by
  funext i
  ext a
  rw [mem_leftTrace,mem_leftTrace,exchange_has_of_ne (hu ⟨i,a⟩).1.symm (hv ⟨i,a⟩).1.symm]

theorem loneAgrees_exchangeLone {A S : VS} {u v : V} (h : u ≠ v)
    (hu : loneCoordinate u) (hv : loneCoordinate v) :
    LoneAgrees (exchange u v A) (exchange u v S) ↔ LoneAgrees A S := by
  have preserve {X Y : VS} (hh : LoneAgrees X Y) :
      LoneAgrees (exchange u v X) (exchange u v Y) := by
    intro x hx
    by_cases h1 : x = u
    · subst x
      rw [exchange_has_left,exchange_has_left]
      exact hh v hv
    by_cases h2 : x = v
    · subst x
      rw [exchange_has_right h,exchange_has_right h]
      exact hh u hu
    · rw [exchange_has_of_ne h1 h2,exchange_has_of_ne h1 h2]
      exact hh x hx
  constructor
  · intro hh
    simpa only [exchange_exchange h] using preserve hh
  · exact preserve

noncomputable def afterOddTraceRank (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) : Finset VS := by
  classical
  exact ((vertexSets ell).items.toFinset).filter (fun A =>
    ordinaryShift
      (ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell))
      (terminalSingle j hj) .centre A ∧ LoneAgrees A S ∧ leftTrace A = L)

theorem mem_afterOddTraceRank (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (A : VS) :
    A ∈ afterOddTraceRank j hj S L r ↔
      ordinaryShift
        (ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell))
        (terminalSingle j hj) .centre A ∧ LoneAgrees A S ∧ leftTrace A = L := by
  classical
  simp [afterOddTraceRank,(vertexSets ell).full]

theorem oddShift_markFibre_union (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ)
    (hs : LoneCompatible S) (ht : LoneCompatible (exchange (terminalSingle j hj) .centre S))
    (hy : Has S (terminalSingle j hj)) (hc : ¬ Has S .centre) :
    afterOddTraceRank j hj S L r =
      fixedTraceRank S L r ∪ ((fixedTraceRank (exchange (terminalSingle j hj) .centre S) L r).map
        (exchangeEmb (terminalSingle_ne_centre j hj))) := by
  classical
  ext A
  rw [mem_afterOddTraceRank,Finset.mem_union,mem_map_exchangeEmb,
    mem_fixedTraceRank _ _ _ hs,mem_fixedTraceRank _ _ _ ht,
    loneAgrees_exchangeLone (terminalSingle_ne_centre j hj) (terminalSingle_lone j hj) centre_lone,
    leftTrace_exchangeLone A (terminalSingle_lone j hj) centre_lone]
  constructor
  · rintro ⟨hU,hL,hT⟩
    have hy' := (hL _ (terminalSingle_lone j hj)).mpr hy
    have hc' : ¬ Has A .centre := fun h => hc ((hL _ centre_lone).mp h)
    rcases hU with ⟨_,hh,_⟩ | ⟨_,_,hF|hF⟩ | ⟨hh,_,_⟩ | ⟨hh,_,_⟩
    · exact (hc' hh).elim
    · exact Or.inl ⟨hF,hL,hT⟩
    · exact Or.inr ⟨hF,hL,hT⟩
    · exact (hh hy').elim
    · exact (hh hy').elim
  · intro h
    rcases h with ⟨hF,hL,hT⟩|⟨hF,hL,hT⟩
    · exact ⟨Or.inr (Or.inl ⟨(hL _ (terminalSingle_lone j hj)).mpr hy,
          fun h => hc ((hL _ centre_lone).mp h),Or.inl hF⟩),hL,hT⟩
    · exact ⟨Or.inr (Or.inl ⟨(hL _ (terminalSingle_lone j hj)).mpr hy,
          fun h => hc ((hL _ centre_lone).mp h),Or.inr hF⟩),hL,hT⟩

theorem oddShift_commonFibre_inter (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ)
    (hs : LoneCompatible S) (ht : LoneCompatible (exchange (terminalSingle j hj) .centre S)) :
    fixedTraceRank S L r ∩ ((fixedTraceRank (exchange (terminalSingle j hj) .centre S) L r).map
        (exchangeEmb (terminalSingle_ne_centre j hj))) =
      flaggedTraceRank S L (fun i => ArmBoundary S i ∨ ArmBoundary (exchange (terminalSingle j hj) .centre S) i) r := by
  classical
  ext A
  rw [Finset.mem_inter,mem_map_exchangeEmb,mem_commonMarkedRank _ _ _ _ _ hs ht]

theorem oddShift_markFibre_card (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ)
    (hs : LoneCompatible S) (ht : LoneCompatible (exchange (terminalSingle j hj) .centre S))
    (hy : Has S (terminalSingle j hj)) (hc : ¬ Has S .centre) :
    (afterOddTraceRank j hj S L r).card +
      (flaggedTraceRank S L (fun i => ArmBoundary S i ∨ ArmBoundary (exchange (terminalSingle j hj) .centre S) i) r).card =
      (fixedTraceRank S L r).card + (fixedTraceRank (exchange (terminalSingle j hj) .centre S) L r).card := by
  classical
  rw [oddShift_markFibre_union j hj S L r hs ht hy hc,
    ← oddShift_commonFibre_inter j hj S L r hs ht,Finset.card_union_add_card_inter,Finset.card_map]

theorem oddShift_hubFibre_eq (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ)
    (hs : LoneCompatible S) (ht : LoneCompatible (exchange (terminalSingle j hj) .centre S))
    (hy : ¬ Has S (terminalSingle j hj)) (hc : Has S .centre) :
    afterOddTraceRank j hj S L r =
      flaggedTraceRank S L (fun i => ArmBoundary S i ∨ ArmBoundary (exchange (terminalSingle j hj) .centre S) i) r := by
  classical
  ext A
  rw [mem_afterOddTraceRank,mem_commonMarkedRank _ _ _ _ _ hs ht,
    mem_fixedTraceRank _ _ _ hs,mem_fixedTraceRank _ _ _ ht,
    loneAgrees_exchangeLone (terminalSingle_ne_centre j hj) (terminalSingle_lone j hj) centre_lone,
    leftTrace_exchangeLone A (terminalSingle_lone j hj) centre_lone]
  constructor
  · rintro ⟨hU,hL,hT⟩
    have hc' := (hL _ centre_lone).mpr hc
    have hy' : ¬ Has A (terminalSingle j hj) := fun h => hy ((hL _ (terminalSingle_lone j hj)).mp h)
    rcases hU with ⟨hh,_,_⟩ | ⟨hh,_,_⟩ | ⟨_,_,hF,hF'⟩ | ⟨_,hh,_⟩
    · exact (hy' hh).elim
    · exact (hy' hh).elim
    · exact ⟨⟨hF,hL,hT⟩,⟨hF',hL,hT⟩⟩
    · exact (hh hc').elim
  · rintro ⟨⟨hF,hL,hT⟩,⟨hF',_,_⟩⟩
    exact ⟨Or.inr (Or.inr (Or.inl ⟨fun h => hy ((hL _ (terminalSingle_lone j hj)).mp h),
      (hL _ centre_lone).mpr hc,hF,hF'⟩)),hL,hT⟩

theorem oddShift_neitherFibre_eq (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (hs : LoneCompatible S)
    (hy : ¬ Has S (terminalSingle j hj)) (hc : ¬ Has S .centre) :
    afterOddTraceRank j hj S L r = fixedTraceRank S L r := by
  classical
  ext A
  rw [mem_afterOddTraceRank,mem_fixedTraceRank _ _ _ hs]
  constructor
  · rintro ⟨hU,hL,hT⟩
    have hc' : ¬ Has A .centre := fun h => hc ((hL _ centre_lone).mp h)
    have hy' : ¬ Has A (terminalSingle j hj) := fun h => hy ((hL _ (terminalSingle_lone j hj)).mp h)
    rcases hU with ⟨hh,_,_⟩ | ⟨hh,_,_⟩ | ⟨_,hh,_,_⟩ | ⟨_,_,hF⟩
    · exact (hy' hh).elim
    · exact (hy' hh).elim
    · exact (hc' hh).elim
    · exact ⟨hF,hL,hT⟩
  · rintro ⟨hF,hL,hT⟩
    exact ⟨Or.inr (Or.inr (Or.inr ⟨fun h => hy ((hL _ (terminalSingle_lone j hj)).mp h),
      fun h => hc ((hL _ centre_lone).mp h),hF⟩)),hL,hT⟩

theorem oddShift_markFibre_incompatible_opposite (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (hs : LoneCompatible S)
    (ht : ¬ LoneCompatible (exchange (terminalSingle j hj) .centre S))
    (hy : Has S (terminalSingle j hj)) (hc : ¬ Has S .centre) :
    afterOddTraceRank j hj S L r = fixedTraceRank S L r := by
  classical
  ext A
  rw [mem_afterOddTraceRank,mem_fixedTraceRank _ _ _ hs]
  constructor
  · rintro ⟨hU,hL,hT⟩
    have hy' := (hL _ (terminalSingle_lone j hj)).mpr hy
    have hc' : ¬ Has A .centre := fun h => hc ((hL _ centre_lone).mp h)
    rcases hU with ⟨_,hh,_⟩ | ⟨_,_,hF|hF⟩ | ⟨hh,_,_⟩ | ⟨hh,_,_⟩
    · exact (hc' hh).elim
    · exact ⟨hF,hL,hT⟩
    · have hL' := (loneAgrees_exchangeLone (terminalSingle_ne_centre j hj)
          (terminalSingle_lone j hj) centre_lone).mpr hL
      have hh := (actualShift_iff_admissible _).mp ((spiderShift_rank r _).mp hF).1
      exact (ht ((loneCompatible_congr hL').mp hh.1)).elim
    · exact (hh hy').elim
    · exact (hh hy').elim
  · rintro ⟨hF,hL,hT⟩
    exact ⟨Or.inr (Or.inl ⟨(hL _ (terminalSingle_lone j hj)).mpr hy,
      fun h => hc ((hL _ centre_lone).mp h),Or.inl hF⟩),hL,hT⟩

#print axioms oddShift_markFibre_card
#print axioms oddShift_hubFibre_eq
#print axioms oddShift_markFibre_incompatible_opposite

end General.Strict
