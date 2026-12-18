module

/- SPDX-License-Identifier: MIT -/
public import General.StrictProjectedOddTrace
public import General.StrictAmbientMarginals

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell
noncomputable local instance : DecidableEq VS := Classical.decEq _

def SelectedTraceAgrees (A S : VS) : Prop :=
  ∀ x ∈ selectedVertices ell, Has A x ↔ Has S x

theorem selectedTraceAgrees_iff (A S : VS) :
    SelectedTraceAgrees A S ↔ leftTrace A = leftTrace S ∧ LoneAgreesOffHub A S := by
  classical
  constructor
  · intro h
    constructor
    · funext i
      ext a
      rw [mem_leftTrace,mem_leftTrace]
      exact h _ (selected_pair_left _)
    · intro x hl hc
      rcases (loneCoordinate_iff x).mp hl with rfl|⟨j,hj,rfl⟩
      · exact (hc rfl).elim
      · exact h _ (terminalSingle_selected j hj)
  · rintro ⟨hl,hs⟩ x hx
    by_cases hL : ∃ p, x = pairLeft p
    · obtain ⟨⟨i,a⟩,rfl⟩ := hL
      rw [← mem_leftTrace A,← mem_leftTrace S,hl]
    by_cases hR : ∃ p, x = pairRight p
    · obtain ⟨p,rfl⟩ := hR
      exact (selected_pair_right_absent p hx).elim
    exact hs x (fun p => ⟨fun h => hL ⟨p,h⟩,fun h => hR ⟨p,h⟩⟩)
      ((selectedVertices_iff x).mp hx).2

noncomputable def projectedEvenTraceRank (S : VS) (L : ArmTraces ell) (r : ℕ) : Finset VS := by
  classical
  exact ((vertexSets ell).items.toFinset).filter (fun A =>
    ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell) A ∧
      LoneAgreesOffHub A S ∧ leftTrace A = L)

theorem mem_projectedEvenTraceRank (S : VS) (L : ArmTraces ell) (r : ℕ) (A : VS) :
    A ∈ projectedEvenTraceRank S L r ↔
      ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell) A ∧
      LoneAgreesOffHub A S ∧ leftTrace A = L := by
  classical
  simp [projectedEvenTraceRank,(vertexSets ell).full]

theorem projectedEvenTraceRank_union (hEven : ∀ i, ell i % 2 = 0)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (hc : ¬ Has S .centre) :
    projectedEvenTraceRank S L r = fixedTraceRank S L r ∪ fixedTraceRank (addHub S) L r := by
  classical
  ext A
  rw [mem_projectedEvenTraceRank,Finset.mem_union,mem_fixedTraceRank _ _ _ (allEven_lone_compatible hEven S),
    mem_fixedTraceRank _ _ _ (allEven_lone_compatible hEven (addHub S))]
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

theorem projectedEvenTraceRank_card (hEven : ∀ i, ell i % 2 = 0)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (hc : ¬ Has S .centre) :
    (projectedEvenTraceRank S L r).card =
      (fixedTraceRank S L r).card + (fixedTraceRank (addHub S) L r).card := by
  classical
  rw [projectedEvenTraceRank_union hEven S L r hc,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro A hA hB
  have h1 := ((mem_fixedTraceRank _ _ _ (allEven_lone_compatible hEven S) A).mp hA).2.1 .centre centre_lone
  have h2 := ((mem_fixedTraceRank _ _ _ (allEven_lone_compatible hEven (addHub S)) A).mp hB).2.1 .centre centre_lone
  exact hc (h1.mp (h2.mpr (addHub_has_centre S)))

noncomputable def evenTraceLength (L : ArmTraces ell) (offset : ℤ) (i : Fin m) : ℤ :=
  ((ell i / 2 : ℕ) : ℤ) - (L i).card - offset

theorem even_boundaryLength (hEven : ∀ i, ell i % 2 = 0)
    (S : VS) (L : ArmTraces ell) :
    boundaryLength L (ArmBoundary S) =
      evenTraceLength L (if S .centre then 1 else 0) := by
  classical
  funext i
  have h := allEven_hub_boundary hEven S i
  unfold boundaryLength evenTraceLength
  by_cases hs : S .centre = true
  · rw [ite_eq_left (h.mpr hs)]
    simp [hs]
  · have hs' : S .centre = false := Bool.eq_false_iff.mpr hs
    rw [ite_eq_right (fun hh => hs (h.mp hh))]
    simp [hs']

theorem projectedEvenTraceRank_as_signedForest (hEven : ∀ i, ell i % 2 = 0)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (hc : ¬ Has S .centre) (hOff : traceOffset S L ≤ r) :
    ((projectedEvenTraceRank S L r).card : ℚ) =
      signedForest (evenTraceLength L 0) (r - traceOffset S L) +
        seriesShift (signedForest (evenTraceLength L 1)) (r - traceOffset S L) := by
  classical
  let T := addHub S
  rw [projectedEvenTraceRank_card hEven S L r hc,Nat.cast_add,
    ← flaggedTraceRank_eq_fixed S L r (allEven_lone_compatible hEven S),
    ← flaggedTraceRank_eq_fixed T L r (allEven_lone_compatible hEven T),
    flagged_rank_as_signedForest _ _ _ _ hOff,even_boundaryLength hEven]
  change signedForest (evenTraceLength L _) _ +
    ((flaggedTraceRank T L (ArmBoundary T) r).card : ℚ) = _
  have hSf : S .centre = false := Bool.eq_false_iff.mpr hc
  simp only [hSf,Bool.false_eq_true,ite_false]
  have hT := traceOffset_addHub S L hc
  by_cases hp : traceOffset T L ≤ r
  · rw [flagged_rank_as_signedForest _ _ _ _ hp,even_boundaryLength hEven]
    have hTc : T .centre = true := addHub_has_centre S
    simp only [hTc,ite_true]
    have he : r - traceOffset S L = (r - traceOffset T L) + 1 := by
      change traceOffset T L = traceOffset S L + 1 at hT
      omega
    rw [he]
    rfl
  · rw [flagged_rank_below_offset _ _ _ _ (Nat.lt_of_not_ge hp)]
    have he : r - traceOffset S L = 0 := by
      change traceOffset T L = traceOffset S L + 1 at hT
      omega
    simp [he,seriesShift]

theorem mem_projectedOddTraceRank_selected (S : VS) (j : Fin m) (hj : ell j % 2 = 1)
    (r : ℕ) (A : VS) :
    A ∈ projectedOddTraceRank j hj S (leftTrace S) r ↔
      ordinaryShift
        (ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell))
        (terminalSingle j hj) .centre A ∧ SelectedTraceAgrees A S := by
  rw [mem_projectedOddTraceRank,selectedTraceAgrees_iff]
  tauto

theorem mem_projectedEvenTraceRank_selected (S : VS) (r : ℕ) (A : VS) :
    A ∈ projectedEvenTraceRank S (leftTrace S) r ↔
      ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell) A ∧
        SelectedTraceAgrees A S := by
  rw [mem_projectedEvenTraceRank,selectedTraceAgrees_iff]
  tauto

/-- Two distinct specified traces have disjoint actual fibres. -/
theorem projectedOddTraceRank_disjoint {S T : VS} (j : Fin m) (hj : ell j % 2 = 1) (r : ℕ)
    (h : ¬ SelectedTraceAgrees S T) :
    Disjoint (projectedOddTraceRank j hj S (leftTrace S) r)
      (projectedOddTraceRank j hj T (leftTrace T) r) := by
  apply Finset.disjoint_left.mpr
  intro A hS hT
  have ha := ((mem_projectedOddTraceRank_selected S j hj r A).mp hS).2
  have hb := ((mem_projectedOddTraceRank_selected T j hj r A).mp hT).2
  exact h (fun x hx => (ha x hx).symm.trans (hb x hx))

theorem projectedEvenTraceRank_disjoint {S T : VS} (r : ℕ) (h : ¬ SelectedTraceAgrees S T) :
    Disjoint (projectedEvenTraceRank S (leftTrace S) r)
      (projectedEvenTraceRank T (leftTrace T) r) := by
  apply Finset.disjoint_left.mpr
  intro A hS hT
  have ha := ((mem_projectedEvenTraceRank_selected S r A).mp hS).2
  have hb := ((mem_projectedEvenTraceRank_selected T r A).mp hT).2
  exact h (fun x hx => (ha x hx).symm.trans (hb x hx))

#print axioms selectedTraceAgrees_iff
#print axioms projectedEvenTraceRank_as_signedForest
#print axioms mem_projectedOddTraceRank_selected

end General.Strict
