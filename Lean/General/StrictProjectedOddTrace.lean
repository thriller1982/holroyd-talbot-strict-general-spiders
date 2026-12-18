module

/- SPDX-License-Identifier: MIT -/
public import General.StrictRankProductBridge

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell
noncomputable local instance : DecidableEq VS := Classical.decEq _

noncomputable def addHub (S : VS) : VS := ofPredicate (fun x => x = .centre ∨ Has S x)

theorem addHub_has (S : VS) (x : V) : Has (addHub S) x ↔ x = .centre ∨ Has S x :=
  ofPredicate_has _ _

theorem addHub_has_off (S : VS) {x : V} (hx : x ≠ .centre) :
    Has (addHub S) x ↔ Has S x := by rw [addHub_has]; simp [hx]

theorem addHub_has_centre (S : VS) : Has (addHub S) .centre :=
  (addHub_has S .centre).mpr (Or.inl rfl)

theorem loneSet_addHub (S : VS) : loneSet (addHub S) = insert .centre (loneSet S) := by
  classical
  ext x
  simp only [loneSet,Finset.mem_filter,mem_asFiniteSet,addHub_has,Finset.mem_insert]
  constructor
  · rintro ⟨rfl|hs,hl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hs,hl⟩
  · rintro (rfl|⟨hs,hl⟩)
    · exact ⟨Or.inl rfl,centre_lone⟩
    · exact ⟨Or.inr hs,hl⟩

theorem traceOffset_addHub (S : VS) (L : ArmTraces ell) (hc : ¬ Has S .centre) :
    traceOffset (addHub S) L = traceOffset S L + 1 := by
  classical
  have hn : Vertex.centre ∉ loneSet S := by simpa [loneSet,centre_lone] using hc
  rw [traceOffset,loneSet_addHub,Finset.card_insert_of_notMem hn,traceOffset]
  omega

def LoneAgreesOffHub (A S : VS) : Prop :=
  ∀ x, loneCoordinate x → x ≠ .centre → (Has A x ↔ Has S x)

noncomputable def projectedOddTraceRank (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) : Finset VS := by
  classical
  exact ((vertexSets ell).items.toFinset).filter (fun A =>
    ordinaryShift
      (ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell))
      (terminalSingle j hj) .centre A ∧ LoneAgreesOffHub A S ∧ leftTrace A = L)

theorem mem_projectedOddTraceRank (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (A : VS) :
    A ∈ projectedOddTraceRank j hj S L r ↔
      ordinaryShift
        (ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell))
        (terminalSingle j hj) .centre A ∧ LoneAgreesOffHub A S ∧ leftTrace A = L := by
  classical
  simp [projectedOddTraceRank,(vertexSets ell).full]

theorem projectedOddTraceRank_union (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (hc : ¬ Has S .centre) :
    projectedOddTraceRank j hj S L r =
      afterOddTraceRank j hj S L r ∪ afterOddTraceRank j hj (addHub S) L r := by
  classical
  ext A
  rw [mem_projectedOddTraceRank,Finset.mem_union,mem_afterOddTraceRank,mem_afterOddTraceRank]
  constructor
  · rintro ⟨hO,hL,hT⟩
    by_cases hA : Has A .centre
    · refine Or.inr ⟨hO,fun x hx => ?_,hT⟩
      by_cases he : x = .centre
      · subst x
        exact ⟨fun _ => addHub_has_centre S,fun _ => hA⟩
      · exact (hL x hx he).trans (addHub_has_off S he).symm
    · refine Or.inl ⟨hO,fun x hx => ?_,hT⟩
      by_cases he : x = .centre
      · subst x
        exact ⟨fun h => (hA h).elim,fun h => (hc h).elim⟩
      · exact hL x hx he
  · rintro (⟨hO,hL,hT⟩|⟨hO,hL,hT⟩)
    · exact ⟨hO,fun x hx _ => hL x hx,hT⟩
    · exact ⟨hO,fun x hx he => (hL x hx).trans (addHub_has_off S he),hT⟩

theorem projectedOddTraceRank_card (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (hc : ¬ Has S .centre) :
    (projectedOddTraceRank j hj S L r).card =
      (afterOddTraceRank j hj S L r).card + (afterOddTraceRank j hj (addHub S) L r).card := by
  classical
  rw [projectedOddTraceRank_union j hj S L r hc,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro A hA hB
  have h1 := ((mem_afterOddTraceRank j hj S L r A).mp hA).2.1 .centre centre_lone
  have h2 := ((mem_afterOddTraceRank j hj (addHub S) L r A).mp hB).2.1 .centre centre_lone
  exact hc (h1.mp (h2.mpr (addHub_has_centre S)))

theorem afterOddTraceRank_hub_incompatible (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (hc : Has S .centre) (hn : ¬ LoneCompatible S) :
    afterOddTraceRank j hj S L r = ∅ := by
  classical
  ext A
  rw [mem_afterOddTraceRank]
  simp only [Finset.notMem_empty,iff_false]
  rintro ⟨hO,hL,_⟩
  have hA := (hL _ centre_lone).mpr hc
  rcases shift_origin hO with hh|hh
  · exact hn ((loneCompatible_congr hL).mp
      ((actualShift_iff_admissible A).mp ((spiderShift_rank r A).mp hh).1).1)
  · exact hh.2.1 hA

def OtherSinglesAbsent (S : VS) (j : Fin m) : Prop :=
  ∀ i (_hi : i ≠ j) (ho : ell i % 2 = 1), ¬ Has S (terminalSingle i ho)

theorem addHub_compatible_iff (S : VS) (j : Fin m) (hj : ell j % 2 = 1)
    (hy : ¬ Has S (terminalSingle j hj)) :
    LoneCompatible (addHub S) ↔ OtherSinglesAbsent S j := by
  constructor
  · intro h i _ ho ha
    exact h i ho (addHub_has_centre S) ((addHub_has_off S (terminalSingle_ne_centre i ho)).mpr ha)
  · intro h i ho _ ha
    have hh := (addHub_has_off S (terminalSingle_ne_centre i ho)).mp ha
    by_cases he : i = j
    · subst i
      exact hy hh
    · exact h i he ho hh

theorem afterOddTraceRank_below_offset (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (h : r < traceOffset S L) :
    afterOddTraceRank j hj S L r = ∅ := by
  classical
  ext A
  rw [mem_afterOddTraceRank]
  simp only [Finset.notMem_empty,iff_false]
  rintro ⟨hO,hL,hT⟩
  have he : traceSet S L (rightTrace A) = A := by
    rw [← hT]
    exact traceSet_of_loneAgrees hL
  have hr : card A = r := by
    obtain ⟨B,hB,rfl⟩ := (movedSet_image (terminalSingle_ne_centre j hj)).mp hO
    rw [movedSet_card]
    exact ((spiderShift_rank r B).mp hB).2
  rw [← he,traceSet_card] at hr
  unfold traceOffset at h
  omega

noncomputable def oddSecondaryLength (S : VS) (L : ArmTraces ell) (j : Fin m)
    (hj : ell j % 2 = 1) (i : Fin m) : ℤ := by
  classical
  exact ((ell i / 2 : ℕ) : ℤ) - (L i).card -
    (if i = j then 1 + (if Has S (terminalSingle j hj) then 1 else 0)
     else if ell i % 2 = 0 then 1 else 0)

theorem secondary_eq_moved (S : VS) (L : ArmTraces ell) (j : Fin m) (hj : ell j % 2 = 1)
    (hy : Has S (terminalSingle j hj)) (hc : ¬ Has S .centre) (hOther : OtherSinglesAbsent S j) :
    oddSecondaryLength S L j hj =
      movedBoundaryLength (exchange (terminalSingle j hj) .centre S) L j := by
  classical
  funext i
  by_cases hh : i = j
  · subst i
    simp [oddSecondaryLength,movedBoundaryLength,hy]
  · have hB := (oddFlag_other_arm S j hj hy hc i hh).2
    have hNo : ¬ ∃ h : ell i % 2 = 1, Has S (terminalSingle i h) :=
      fun ⟨h,hh'⟩ => hOther i hh h hh'
    have hBe : ArmBoundary (exchange (terminalSingle j hj) .centre S) i ↔ ell i % 2 = 0 :=
      hB.trans (by simp [hNo])
    simp [oddSecondaryLength,movedBoundaryLength,boundaryLength,hh,hBe]

theorem secondary_eq_hubCommon (S : VS) (L : ArmTraces ell) (j : Fin m) (hj : ell j % 2 = 1)
    (hy : ¬ Has S (terminalSingle j hj)) (hOther : OtherSinglesAbsent S j) :
    oddSecondaryLength S L j hj =
      boundaryLength L (fun i => ArmBoundary (addHub S) i ∨
        ArmBoundary (exchange (terminalSingle j hj) .centre (addHub S)) i) := by
  classical
  let T := addHub S
  let U := exchange (terminalSingle j hj) .centre T
  have htY : ¬ Has T (terminalSingle j hj) :=
    fun h => hy ((addHub_has_off S (terminalSingle_ne_centre j hj)).mp h)
  have huC : ¬ Has U .centre := fun h =>
    htY ((exchange_has_right (terminalSingle_ne_centre j hj) T).mp h)
  have huY : Has U (terminalSingle j hj) := (exchange_has_left T).mpr (addHub_has_centre S)
  funext i
  change _ = boundaryLength L (fun i => ArmBoundary T i ∨ ArmBoundary U i) i
  by_cases hh : i = j
  · subst i
    have hB : ArmBoundary T j ∨ ArmBoundary U j := Or.inr (Or.inr ⟨hj,huY⟩)
    simp [oddSecondaryLength,boundaryLength,hy,hB]
  · have htOther (hi : ell i % 2 = 1) : ¬ Has T (terminalSingle i hi) := fun h =>
      hOther i hh hi ((addHub_has_off S (terminalSingle_ne_centre i hi)).mp h)
    have huOther (hi : ell i % 2 = 1) : ¬ Has U (terminalSingle i hi) := fun h =>
      htOther hi ((exchange_has_of_ne (terminalSingle_other_ne hh hi hj) (terminalSingle_ne_centre i hi) T).mp h)
    have hBt : ArmBoundary T i ↔ ell i % 2 = 0 := by
      unfold ArmBoundary
      have hTc : Has T .centre := addHub_has_centre S
      simp [hTc,htOther]
    have hBu : ¬ ArmBoundary U i := by
      unfold ArmBoundary
      simp [huC,huOther]
    simp [oddSecondaryLength,boundaryLength,hh,hBt,hBu]

theorem projectedOddTraceRank_as_signedForest (S : VS) (L : ArmTraces ell) (j : Fin m)
    (hj : ell j % 2 = 1) (r : ℕ) (hc : ¬ Has S .centre) (hOff : traceOffset S L ≤ r) :
    ((projectedOddTraceRank j hj S L r).card : ℚ) =
      signedForest (boundaryLength L (ArmBoundary S)) (r - traceOffset S L) +
        @ite ℚ (OtherSinglesAbsent S j) (Classical.propDecidable _)
          (seriesShift (signedForest (oddSecondaryLength S L j hj)) (r - traceOffset S L)) 0 := by
  classical
  have hs : LoneCompatible S := fun _ _ h => (hc h).elim
  rw [projectedOddTraceRank_card j hj S L r hc,Nat.cast_add]
  by_cases hy : Has S (terminalSingle j hj)
  · have htNo : ¬ LoneCompatible (addHub S) := fun h =>
      h j hj (addHub_has_centre S) ((addHub_has_off S (terminalSingle_ne_centre j hj)).mpr hy)
    rw [afterOddTraceRank_hub_incompatible j hj _ _ _ (addHub_has_centre S) htNo]
    simp only [Finset.card_empty,Nat.cast_zero,add_zero]
    by_cases hOther : OtherSinglesAbsent S j
    · have hSwap := (markedOpposite_compatible_iff S j hj hy hc).mpr hOther
      rw [ite_eq_left hOther,oddShift_markFibre_as_signedForest j hj S L r hOff hs hSwap hy hc,
        secondary_eq_moved S L j hj hy hc hOther]
    · have hSwap := fun h => hOther ((markedOpposite_compatible_iff S j hj hy hc).mp h)
      rw [ite_eq_right hOther,add_zero,oddShift_noOpposite_as_signedForest j hj S L r hOff hs hSwap hy hc]
  · rw [oddShift_neither_as_signedForest j hj S L r hOff hs hy hc]
    by_cases hOther : OtherSinglesAbsent S j
    · rw [ite_eq_left hOther]
      let T := addHub S
      have ht := (addHub_compatible_iff S j hj hy).mpr hOther
      have htY : ¬ Has T (terminalSingle j hj) := fun h =>
        hy ((addHub_has_off S (terminalSingle_ne_centre j hj)).mp h)
      have htSwap : LoneCompatible (exchange (terminalSingle j hj) .centre T) := by
        intro i hi h
        exact ((exchange_has_right (terminalSingle_ne_centre j hj) T).mp h |> htY).elim
      have hShift := traceOffset_addHub S L hc
      by_cases hP : traceOffset T L ≤ r
      · rw [oddShift_hubFibre_as_signedForest j hj T L r hP ht htSwap htY (addHub_has_centre S),
          secondary_eq_hubCommon S L j hj hy hOther]
        change _ + signedForest _ (r-traceOffset T L) = _
        rw [show r - traceOffset S L = (r - traceOffset T L)+1 by
          change traceOffset T L = traceOffset S L + 1 at hShift
          omega]
        rfl
      · have hb : r < traceOffset T L := Nat.lt_of_not_ge hP
        rw [afterOddTraceRank_below_offset j hj T L r hb]
        have hr : r - traceOffset S L = 0 := by
          change traceOffset T L = traceOffset S L + 1 at hShift
          omega
        simp [hr,seriesShift]
    · have htNo := fun h => hOther ((addHub_compatible_iff S j hj hy).mp h)
      rw [ite_eq_right hOther,afterOddTraceRank_hub_incompatible j hj _ _ _ (addHub_has_centre S) htNo]
      simp

#print axioms projectedOddTraceRank_as_signedForest

end General.Strict
