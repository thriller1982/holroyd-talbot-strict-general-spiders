module

/- SPDX-License-Identifier: MIT -/
public import General.StrictArmOptionalPartition

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

theorem selectedFibre_rank_below (F : VS → Prop) (r : ℕ) (T : Finset V)
    (hR : ∀ A, F A → card A = r) (ht : r < T.card) :
    selectedFibre F T = ∅ := by
  classical
  ext A
  rw [selectedFibre,mem_familyFinset]
  simp only [Finset.notMem_empty,iff_false]
  rintro ⟨hF,hT⟩
  have hh : selectTrace A ⊆ asFiniteSet A := by
    intro x hx
    exact mem_asFiniteSet.mpr (selectTrace_mem A x |>.mp hx).2
  have hh' := Finset.card_le_card hh
  rw [hT,asFiniteSet_card,hR A hF] at hh'
  omega

theorem evenFullTrace_as_delay (hEven : ∀ i, ell i % 2 = 0)
    (T : Finset V) (hT : T ⊆ selectedFinset ell) (r : ℕ) :
    ((projectedEvenTraceRank (traceWitness T) (leftTrace (traceWitness T)) r).card : ℚ) =
      delaySeries T.card (seriesAdd
        (signedForest (fun i => ((ell i/2 : ℕ) : ℤ) - (traceOnArm T i).card))
        (seriesShift (signedForest (fun i => ((ell i/2 : ℕ) : ℤ) - (traceOnArm T i).card - 1)))) r := by
  classical
  let S := traceWitness T
  have hC := traceWitness_no_hub hT
  have ho : traceOffset S (leftTrace S) = T.card := traceWitness_offset hT
  by_cases hh : T.card ≤ r
  · rw [delaySeries,ite_eq_left hh,projectedEvenTraceRank_as_signedForest hEven S _ r hC (ho.symm ▸ hh),ho]
    unfold seriesAdd evenTraceLength
    have hg (i : Fin m) : (traceOnArm T i).card = (leftTrace S i).card := by
      rw [traceOnArm_card_parts hT,chosenSingle_card]
      have hN : ¬ ∃ h : ell i % 2 = 1, Has S (terminalSingle i h) := by
        rintro ⟨h,_⟩
        have := hEven i
        omega
      rw [ite_eq_right hN,Nat.add_zero]
    simp only [hg,sub_zero,S]
  · have hBelow : projectedEvenTraceRank S (leftTrace S) r = ∅ := by
      rw [← selectedFibre_as_even r T hT]
      apply selectedFibre_rank_below _ r T _ (Nat.lt_of_not_ge hh)
      intro A hA
      exact ((spiderShift_rank r A).mp hA).2
    rw [delaySeries,ite_eq_right hh,hBelow,Finset.card_empty,Nat.cast_zero]

theorem traceOnArm_optional (H E : Finset V) (i : Fin m) :
    traceOnArm (optionalVertices H E) i =
      traceOnArm (selectedFinset ell) i \ (traceOnArm H i ∪ traceOnArm E i) := by
  classical
  ext x
  simp only [optionalVertices,mem_traceOnArm,Finset.mem_sdiff,Finset.mem_union]
  tauto

theorem optional_arm_card (H E : Finset V)
    (hH : H ⊆ selectedFinset ell) (hE : E ⊆ selectedFinset ell) (hd : Disjoint H E) (i : Fin m) :
    (traceOnArm (optionalVertices H E) i).card =
      selectedWidth (ell i) - ((traceOnArm H i).card + (traceOnArm E i).card) := by
  classical
  have hSub : traceOnArm H i ∪ traceOnArm E i ⊆ traceOnArm (selectedFinset ell) i :=
    Finset.union_subset (traceOnArm_mono hH i) (traceOnArm_mono hE i)
  have hDis : Disjoint (traceOnArm H i) (traceOnArm E i) :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd)
  rw [traceOnArm_optional,Finset.card_sdiff_of_subset hSub,Finset.card_union_of_disjoint hDis,
    selectedArm_finset_card]

theorem optional_arm_bound (H E : Finset V) (hH : H ⊆ selectedFinset ell) (i : Fin m) :
    (traceOnArm H i).card + (traceOnArm (optionalVertices H E) i).card ≤ selectedWidth (ell i) := by
  classical
  have hD : Disjoint H (optionalVertices H E) := by
    apply Finset.disjoint_left.mpr
    intro x hx ho
    exact (Finset.mem_sdiff.mp ho).2 (Finset.mem_union_left _ hx)
  rw [← traceOnArm_union_card hD,← selectedArm_finset_card (ell:=ell) i]
  exact Finset.card_le_card (traceOnArm_mono (Finset.union_subset hH (Finset.sdiff_subset)) i)

theorem delaySeries_shift_comm (n : ℕ) (f : QSeries) :
    delaySeries n (seriesShift f) = seriesShift (delaySeries n f) := by
  have h := delaySeries_comp n 1 f
  simp only [delaySeries_succ,delaySeries_zero] at h
  exact h

theorem even_conditional_as_signedForest (hEven : ∀ i, ell i % 2 = 0)
    (r : ℕ) (H E : Finset V)
    (hH : H ⊆ selectedFinset ell) (hE : E ⊆ selectedFinset ell) (hd : Disjoint H E) :
    let l := fun i => (ell i : ℤ) - 2 * (traceOnArm H i).card - (traceOnArm E i).card
    ((conditionalFamilyFinset
      (ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell)) H E).card : ℚ) =
      delaySeries H.card (seriesAdd (signedForest l) (seriesShift (signedForest (fun i => l i-1)))) r := by
  classical
  dsimp only
  rw [conditional_even_count_fibres r H E hH hd,Nat.cast_sum]
  let O := optionalVertices H E
  have hO : O ⊆ selectedFinset ell := Finset.sdiff_subset
  have hD : Disjoint H O := by
    apply Finset.disjoint_left.mpr
    intro x hx ho
    exact (Finset.mem_sdiff.mp ho).2 (Finset.mem_union_left _ hx)
  have hW (i : Fin m) : selectedWidth (ell i) = ell i/2 := by
    have := hEven i
    unfold selectedWidth
    omega
  have hSum (bias : ℤ) (hb : bias ≤ 1) (q : ℕ) :
      (∑ R ∈ O.powerset, delaySeries (H ∪ R).card (signedForest (fun i =>
        ((ell i/2 : ℕ) : ℤ) - bias - (traceOnArm (H ∪ R) i).card)) q) =
      delaySeries H.card (signedForest (fun i =>
        (ell i : ℤ) - 2*(traceOnArm H i).card - (traceOnArm E i).card - bias)) q := by
    rw [sum_rank_trace_optional hH hO hD _ _ (by
      intro i
      have hh := optional_arm_bound H E hH i
      rw [hW] at hh
      change (traceOnArm H i).card + (traceOnArm O i).card ≤ ell i/2 at hh
      omega)]
    have hn (i : Fin m) :
        ((ell i/2 : ℕ) : ℤ) - bias - (traceOnArm H i).card + (traceOnArm O i).card =
        (ell i : ℤ) - 2*(traceOnArm H i).card - (traceOnArm E i).card - bias := by
      have hh : (traceOnArm H i ∪ traceOnArm E i) ⊆ traceOnArm (selectedFinset ell) i :=
        Finset.union_subset (traceOnArm_mono hH i) (traceOnArm_mono hE i)
      have hd' : Disjoint (traceOnArm H i) (traceOnArm E i) :=
        Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd)
      have hLE := Finset.card_le_card hh
      rw [Finset.card_union_of_disjoint hd',selectedArm_finset_card,hW] at hLE
      have hO' := optional_arm_card H E hH hE hd i
      rw [hW] at hO'
      have hi := hEven i
      change (traceOnArm O i).card = _ at hO'
      omega
    simp only [hn]
  have hRe :
      (∑ R ∈ O.powerset,
        ((projectedEvenTraceRank (traceWitness (H ∪ R)) (leftTrace (traceWitness (H ∪ R))) r).card : ℚ)) =
      ∑ R ∈ O.powerset,
        (delaySeries (H ∪ R).card
          (signedForest (fun i => ((ell i/2 : ℕ) : ℤ) - 0 - (traceOnArm (H ∪ R) i).card)) r +
          seriesShift (delaySeries (H ∪ R).card
            (signedForest (fun i => ((ell i/2 : ℕ) : ℤ) - 1 - (traceOnArm (H ∪ R) i).card))) r) := by
    apply Finset.sum_congr rfl
    intro R hR
    have hT := Finset.union_subset hH ((Finset.mem_powerset.mp hR).trans hO)
    rw [evenFullTrace_as_delay hEven (H ∪ R) hT r,delaySeries_add,delaySeries_shift_comm]
    unfold seriesAdd
    simp only [sub_zero]
    have he (i : Fin m) : ((ell i/2 : ℕ) : ℤ) - (traceOnArm (H ∪ R) i).card - 1 =
        ((ell i/2 : ℕ) : ℤ) - 1 - (traceOnArm (H ∪ R) i).card := by ring
    simp only [he]
  rw [hRe,Finset.sum_add_distrib,hSum 0 (by omega),delaySeries_add,delaySeries_shift_comm,seriesAdd]
  simp only [sub_zero]
  congr 1
  cases r with
  | zero => simp [seriesShift]
  | succ r =>
    change (∑ R ∈ O.powerset, delaySeries (H ∪ R).card (signedForest (fun i =>
      ((ell i/2 : ℕ) : ℤ) - 1 - (traceOnArm (H ∪ R) i).card)) r) = _
    exact hSum 1 (by omega) r

#print axioms even_conditional_as_signedForest

end General.Strict
