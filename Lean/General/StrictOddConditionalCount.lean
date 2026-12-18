module

/- SPDX-License-Identifier: MIT -/
public import General.StrictEvenConditionalCount
public import General.StrictPathMarginal

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

noncomputable def forbiddenSingles (j : Fin m) : Finset V := by
  classical
  exact (selectedFinset ell).filter (fun x =>
    ∃ (i : Fin m) (_ : i ≠ j) (h : ell i % 2 = 1), x = terminalSingle i h)

theorem mem_forbiddenSingles (j : Fin m) (x : V) :
    x ∈ forbiddenSingles j ↔ ∃ (i : Fin m) (_ : i ≠ j) (h : ell i % 2 = 1), x = terminalSingle i h := by
  classical
  rw [forbiddenSingles,Finset.mem_filter]
  constructor
  · exact And.right
  · rintro ⟨i,hi,ho,rfl⟩
    exact ⟨(mem_selectedFinset _).mpr (terminalSingle_selected i ho),⟨i,hi,ho,rfl⟩⟩

theorem witness_otherSinglesAbsent_iff (T : Finset V) (j : Fin m) :
    OtherSinglesAbsent (traceWitness T) j ↔ Disjoint (forbiddenSingles j) T := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hF ht
    obtain ⟨i,hi,ho,rfl⟩ := (mem_forbiddenSingles j x).mp hF
    exact h i hi ho ((traceWitness_has T _).mpr ht)
  · intro h i hi ho ht
    exact Finset.disjoint_left.mp h ((mem_forbiddenSingles j _).mpr ⟨i,hi,ho,rfl⟩)
      ((traceWitness_has T _).mp ht)

noncomputable def oddSecondBase (j i : Fin m) (ell : Fin m → ℕ) : ℤ :=
  ((ell i/2 : ℕ) : ℤ) - (if i = j ∨ ell i % 2 = 0 then 1 else 0)

theorem oddFullTrace_as_delay (j : Fin m) (hj : ell j % 2 = 1)
    (T : Finset V) (hT : T ⊆ selectedFinset ell) (r : ℕ) :
    ((projectedOddTraceRank j hj (traceWitness T) (leftTrace (traceWitness T)) r).card : ℚ) =
      delaySeries T.card (seriesAdd
        (signedForest (fun i => ((ell i/2 : ℕ) : ℤ) - (traceOnArm T i).card))
        (@ite QSeries (Disjoint (forbiddenSingles j) T) (Classical.propDecidable _)
          (seriesShift (signedForest (fun i => oddSecondBase j i ell - (traceOnArm T i).card)))
          (fun _ => 0))) r := by
  classical
  let S := traceWitness T
  have hc := traceWitness_no_hub hT
  have ho : traceOffset S (leftTrace S) = T.card := traceWitness_offset hT
  by_cases hh : T.card ≤ r
  · rw [delaySeries,ite_eq_left hh,projectedOddTraceRank_as_signedForest S _ j hj r hc (ho.symm ▸ hh),ho]
    have hPrimary : boundaryLength (leftTrace S) (ArmBoundary S) =
        fun i => ((ell i/2 : ℕ) : ℤ) - (traceOnArm T i).card :=
      funext (primaryLength_traceOnArm hT)
    rw [hPrimary]
    unfold seriesAdd
    by_cases hD : Disjoint (forbiddenSingles j) T
    · have hO := (witness_otherSinglesAbsent_iff T j).mpr hD
      rw [ite_eq_left hD,ite_eq_left hO]
      have hSecondary : oddSecondaryLength S (leftTrace S) j hj =
          fun i => oddSecondBase j i ell - (traceOnArm T i).card := by
        funext i
        rw [oddSecondary_traceOnArm hT j hj hO i,oddSecondBase]
        ring
      rw [hSecondary]
    · have hO := fun h => hD ((witness_otherSinglesAbsent_iff T j).mp h)
      rw [ite_eq_right hD,ite_eq_right hO]
  · have hBelow : projectedOddTraceRank j hj S (leftTrace S) r = ∅ := by
      rw [← selectedFibre_as_odd j hj r T hT]
      apply selectedFibre_rank_below _ r T _ (Nat.lt_of_not_ge hh)
      intro A hA
      obtain ⟨B,hB,rfl⟩ := (movedSet_image (terminalSingle_ne_centre j hj)).mp hA
      rw [movedSet_card]
      exact ((spiderShift_rank r B).mp hB).2
    rw [delaySeries,ite_eq_right hh,hBelow,Finset.card_empty,Nat.cast_zero]

theorem optional_disjoint_arm_bound (H O : Finset V) (hH : H ⊆ selectedFinset ell)
    (hO : O ⊆ selectedFinset ell) (hd : Disjoint H O) (i : Fin m) :
    (traceOnArm H i).card + (traceOnArm O i).card ≤ selectedWidth (ell i) := by
  rw [← traceOnArm_union_card hd,← selectedArm_finset_card (ell:=ell) i]
  exact Finset.card_le_card (traceOnArm_mono (Finset.union_subset hH hO) i)

theorem powerset_avoidance (O P : Finset V) :
    (O.powerset.filter fun R => Disjoint P R) = (O \ P).powerset := by
  classical
  ext R
  rw [Finset.mem_filter,Finset.mem_powerset,Finset.mem_powerset]
  constructor
  · rintro ⟨hO,hd⟩ x hx
    exact Finset.mem_sdiff.mpr ⟨hO hx,fun hp => Finset.disjoint_left.mp hd hp hx⟩
  · intro h
    refine ⟨fun x hx => (Finset.mem_sdiff.mp (h hx)).1,Finset.disjoint_left.mpr (fun x hp hx => ?_)⟩
    exact (Finset.mem_sdiff.mp (h hx)).2 hp

noncomputable def oddConditionalLength (j : Fin m) (H E : Finset V) (i : Fin m) : ℤ := by
  classical
  exact oddSecondBase j i ell - (traceOnArm H i).card +
    (traceOnArm (optionalVertices H E \ forbiddenSingles j) i).card

theorem odd_conditional_as_signedForest (j : Fin m) (hj : ell j % 2 = 1)
    (r : ℕ) (H E : Finset V) (hH : H ⊆ selectedFinset ell) (hE : E ⊆ selectedFinset ell)
    (hd : Disjoint H E) :
    let l := fun i => (ell i : ℤ) - 2 * (traceOnArm H i).card - (traceOnArm E i).card
    ((conditionalFamilyFinset
      (ordinaryShift (ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell))
        (terminalSingle j hj) .centre) H E).card : ℚ) =
      delaySeries H.card (seriesAdd (signedForest l)
        (@ite QSeries (Disjoint (forbiddenSingles j) H) (Classical.propDecidable _)
          (seriesShift (signedForest (oddConditionalLength j H E))) (fun _ => 0))) r := by
  classical
  dsimp only
  rw [conditional_odd_count_fibres j hj r H E hH hd,Nat.cast_sum]
  let O := optionalVertices H E
  let P : Finset V := forbiddenSingles j
  let O' := O \ P
  let F (R : Finset V) := signedForest (fun i => ((ell i/2 : ℕ) : ℤ) - (traceOnArm (H ∪ R) i).card)
  let K (R : Finset V) := signedForest (fun i => oddSecondBase j i ell - (traceOnArm (H ∪ R) i).card)
  have hO : O ⊆ selectedFinset ell := Finset.sdiff_subset
  have hO' : O' ⊆ selectedFinset ell := Finset.sdiff_subset.trans hO
  have hD : Disjoint H O := by
    apply Finset.disjoint_left.mpr
    intro x hx ho
    exact (Finset.mem_sdiff.mp ho).2 (Finset.mem_union_left _ hx)
  have hD' : Disjoint H O' := Finset.disjoint_of_subset_right (Finset.sdiff_subset) hD
  have h1 :
      (∑ R ∈ O.powerset, delaySeries (H ∪ R).card (F R) r) =
        delaySeries H.card (signedForest (fun i =>
          (ell i : ℤ) - 2*(traceOnArm H i).card - (traceOnArm E i).card)) r := by
    change (∑ R ∈ O.powerset, delaySeries (H ∪ R).card
      (signedForest (fun i => ((ell i/2 : ℕ) : ℤ) - (traceOnArm (H ∪ R) i).card)) r) = _
    rw [sum_rank_trace_optional hH hO hD _ _ (by
      intro i
      have hh := optional_disjoint_arm_bound H O hH hO hD i
      unfold selectedWidth at hh
      omega)]
    have hLen (i : Fin m) :
        ((ell i/2 : ℕ) : ℤ) - (traceOnArm H i).card + (traceOnArm O i).card =
          (ell i : ℤ) - 2*(traceOnArm H i).card - (traceOnArm E i).card := by
      have hB := optional_arm_bound H E hH i
      have hCard := optional_arm_card H E hH hE hd i
      change (traceOnArm O i).card = _ at hCard
      change (traceOnArm H i).card + (traceOnArm O i).card ≤ _ at hB
      have hSub : traceOnArm H i ∪ traceOnArm E i ⊆ traceOnArm (selectedFinset ell) i :=
        Finset.union_subset (traceOnArm_mono hH i) (traceOnArm_mono hE i)
      have hd' : Disjoint (traceOnArm H i) (traceOnArm E i) :=
        Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd)
      have hl := Finset.card_le_card hSub
      rw [Finset.card_union_of_disjoint hd',selectedArm_finset_card] at hl
      unfold selectedWidth at *
      omega
    simp only [hLen]
  have h2 (q : ℕ) :
      (∑ R ∈ O'.powerset, delaySeries (H ∪ R).card (K R) q) =
        delaySeries H.card (signedForest (oddConditionalLength j H E)) q := by
    unfold K
    rw [sum_rank_trace_optional hH hO' hD' _ _ (by
      intro i
      have hh := optional_disjoint_arm_bound H O' hH hO' hD' i
      unfold selectedWidth at hh
      unfold oddSecondBase
      split <;> omega)]
    rfl
  have hRe :
      (∑ R ∈ O.powerset, ((projectedOddTraceRank j hj (traceWitness (H ∪ R))
        (leftTrace (traceWitness (H ∪ R))) r).card : ℚ)) =
      ∑ R ∈ O.powerset, (delaySeries (H ∪ R).card (F R) r +
        if Disjoint P (H ∪ R) then seriesShift (delaySeries (H ∪ R).card (K R)) r else 0) := by
    apply Finset.sum_congr rfl
    intro R hR
    have hT := Finset.union_subset hH ((Finset.mem_powerset.mp hR).trans hO)
    rw [oddFullTrace_as_delay j hj (H ∪ R) hT r,delaySeries_add]
    unfold seriesAdd
    by_cases h : Disjoint P (H ∪ R)
    · rw [ite_eq_left h,ite_eq_left h,delaySeries_shift_comm]
    · rw [ite_eq_right h,ite_eq_right h]
      simp [delaySeries,F]
  rw [hRe,Finset.sum_add_distrib,h1,delaySeries_add,seriesAdd]
  by_cases hh : Disjoint P H
  · rw [ite_eq_left hh,delaySeries_shift_comm,← Finset.sum_filter]
    have hFilt : (O.powerset.filter fun R => Disjoint P (H ∪ R)) = O'.powerset := by
      rw [← powerset_avoidance O P]
      ext R
      simp only [Finset.mem_filter,Finset.disjoint_union_right,hh,true_and]
    rw [hFilt]
    congr 1
    cases r with
    | zero => simp [seriesShift]
    | succ r =>
      change (∑ R ∈ O'.powerset, delaySeries (H ∪ R).card (K R) r) = _
      exact h2 r
  · rw [ite_eq_right hh]
    simp only [Finset.disjoint_union_right,hh,false_and,ite_false,Finset.sum_const_zero]
    simp [delaySeries]

theorem forbiddenSingles_onArm {j i : Fin m} {x : V} (hx : armTag x = some i) :
    x ∈ forbiddenSingles j ↔ i ≠ j ∧ ∃ h : ell i % 2 = 1, x = terminalSingle i h := by
  rw [mem_forbiddenSingles]
  constructor
  · rintro ⟨k,hk,ho,rfl⟩
    have e : k = i := Option.some.inj hx
    subst k
    exact ⟨hk,ho,rfl⟩
  · rintro ⟨hi,ho,rfl⟩
    exact ⟨i,hi,ho,rfl⟩

noncomputable def oddTau (j : Fin m) (E : Finset V) (i : Fin m) : ℕ := by
  classical
  exact if i = j ∨ ell i % 2 = 0 then 1
    else if ∃ h : ell i % 2 = 1, terminalSingle i h ∈ E then 0 else 1

theorem oddTau_le_one (j : Fin m) (E : Finset V) (i : Fin m) :
    oddTau j E i ≤ 1 := by
  classical
  unfold oddTau
  split
  · decide
  · split <;> decide

theorem oddTau_untouched (j : Fin m) (E : Finset V) (i : Fin m)
    (h : (traceOnArm E i).card = 0) : oddTau j E i = 1 := by
  classical
  unfold oddTau
  split
  · rfl
  · rw [ite_eq_right]
    rintro ⟨hi,hh⟩
    have hm : terminalSingle i hi ∈ traceOnArm E i := mem_traceOnArm.mpr ⟨hh,rfl⟩
    rw [Finset.card_eq_zero.mp h] at hm
    exact Finset.notMem_empty _ hm

theorem traceOnArm_sdiff_forbidden (j i : Fin m) (O : Finset V)
    (h : i = j ∨ ell i % 2 = 0) :
    traceOnArm (O \ forbiddenSingles j) i = traceOnArm O i := by
  classical
  ext x
  simp only [mem_traceOnArm,Finset.mem_sdiff]
  constructor
  · exact fun ⟨⟨hO,_⟩,ht⟩ => ⟨hO,ht⟩
  · rintro ⟨hO,ht⟩
    refine ⟨⟨hO,fun hf => ?_⟩,ht⟩
    obtain ⟨hi,ho,_⟩ := (forbiddenSingles_onArm ht).mp hf
    rcases h with h|h
    · exact hi h
    · omega

theorem traceOnArm_sdiff_forbidden_erase (j i : Fin m) (O : Finset V)
    (hn : i ≠ j) (ho : ell i % 2 = 1) :
    traceOnArm (O \ forbiddenSingles j) i = (traceOnArm O i).erase (terminalSingle i ho) := by
  classical
  ext x
  simp only [mem_traceOnArm,Finset.mem_sdiff,Finset.mem_erase]
  constructor
  · rintro ⟨⟨hO,hF⟩,ht⟩
    exact ⟨fun h => hF ((forbiddenSingles_onArm ht).mpr ⟨hn,ho,h⟩),hO,ht⟩
  · rintro ⟨hx,hO,ht⟩
    refine ⟨⟨hO,fun hh => ?_⟩,ht⟩
    obtain ⟨_,_,h⟩ := (forbiddenSingles_onArm ht).mp hh
    exact hx h

theorem oddConditionalLength_eq_hubLength (j : Fin m) (H E : Finset V)
    (hH : H ⊆ selectedFinset ell) (hE : E ⊆ selectedFinset ell)
    (hd : Disjoint H E) (hF : Disjoint (forbiddenSingles j) H) :
    oddConditionalLength j H E =
      hubLength ell (fun i => (traceOnArm H i).card) (fun i => (traceOnArm E i).card)
        (oddTau j E) := by
  classical
  funext i
  have hh : (traceOnArm H i).card + (traceOnArm E i).card ≤ selectedWidth (ell i) := by
    have hS : traceOnArm H i ∪ traceOnArm E i ⊆ traceOnArm (selectedFinset ell) i :=
      Finset.union_subset (traceOnArm_mono hH i) (traceOnArm_mono hE i)
    have hD : Disjoint (traceOnArm H i) (traceOnArm E i) :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd)
    simpa only [Finset.card_union_of_disjoint hD,selectedArm_finset_card] using Finset.card_le_card hS
  have hCard := optional_arm_card H E hH hE hd i
  unfold oddConditionalLength oddSecondBase oddTau hubLength leftLength
  dsimp only
  by_cases h : i = j ∨ ell i % 2 = 0
  · rw [ite_eq_left h,ite_eq_left h,traceOnArm_sdiff_forbidden _ _ _ h,hCard]
    unfold selectedWidth at *
    omega
  · rw [ite_eq_right h,ite_eq_right h]
    have hn : i ≠ j := fun he => h (Or.inl he)
    have ho : ell i % 2 = 1 := by
      have hh := fun hz => h (Or.inr hz)
      omega
    let x := terminalSingle i ho
    have hx : x ∉ H := fun hm =>
      Finset.disjoint_left.mp hF ((mem_forbiddenSingles j x).mpr ⟨i,hn,ho,rfl⟩) hm
    rw [traceOnArm_sdiff_forbidden_erase _ _ _ hn ho]
    have hEiff : (∃ h : ell i % 2 = 1, terminalSingle i h ∈ E) ↔ x ∈ E :=
      ⟨fun ⟨_,he⟩ => he,fun he => ⟨ho,he⟩⟩
    by_cases hX : x ∈ E
    · have hO : x ∉ traceOnArm (optionalVertices H E) i := fun hm =>
        (Finset.mem_sdiff.mp (mem_traceOnArm.mp hm).1).2 (Finset.mem_union_right H hX)
      rw [ite_eq_left (hEiff.mpr hX),Finset.erase_eq_of_notMem hO,hCard]
      unfold selectedWidth at *
      omega
    · have hO : x ∈ traceOnArm (optionalVertices H E) i :=
        mem_traceOnArm.mpr ⟨Finset.mem_sdiff.mpr
          ⟨(mem_selectedFinset _).mpr (terminalSingle_selected i ho),
            fun hh => (Finset.mem_union.mp hh).elim hx hX⟩,rfl⟩
      rw [ite_eq_right (fun he => hX (hEiff.mp he)),Finset.card_erase_of_mem hO,hCard]
      have hPos := Finset.card_pos.mpr ⟨x,hO⟩
      rw [hCard] at hPos
      unfold selectedWidth at *
      omega

#print axioms odd_conditional_as_signedForest
#print axioms oddConditionalLength_eq_hubLength

end General.Strict
