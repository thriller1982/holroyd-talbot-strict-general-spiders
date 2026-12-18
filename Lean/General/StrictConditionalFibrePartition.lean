module

/- SPDX-License-Identifier: MIT -/
public import General.StrictProjectedEvenTrace

@[expose] public section

namespace General.Strict

open PairSeat
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell
noncomputable local instance : DecidableEq VS := Classical.decEq _

noncomputable def selectedFinset (ell : Fin m → ℕ) : Finset (Vertex ell) := by
  classical
  exact (selectedVertices ell).toFinset

@[simp] theorem mem_selectedFinset (x : V) :
    x ∈ selectedFinset ell ↔ x ∈ selectedVertices ell := by
  classical
  simp [selectedFinset]

noncomputable def selectTrace (A : VS) : Finset V := by
  classical
  exact (selectedFinset ell).filter (Has A)

noncomputable def traceWitness (T : Finset V) : VS := ofPredicate (· ∈ T)

@[simp] theorem traceWitness_has (T : Finset V) (x : V) :
    Has (traceWitness T) x ↔ x ∈ T := ofPredicate_has _ _

theorem selectTrace_sub (A : VS) : selectTrace A ⊆ selectedFinset ell := by
  classical
  exact Finset.filter_subset _ _

theorem selectTrace_mem (A : VS) (x : V) :
    x ∈ selectTrace A ↔ x ∈ selectedVertices ell ∧ Has A x := by
  classical
  simp [selectTrace]

theorem selectedTraceAgrees_witness_iff (A : VS) (T : Finset V) (hT : T ⊆ selectedFinset ell) :
    SelectedTraceAgrees A (traceWitness T) ↔ selectTrace A = T := by
  classical
  constructor
  · intro h
    ext x
    rw [selectTrace_mem]
    constructor
    · rintro ⟨hx,hh⟩
      exact (traceWitness_has T x).mp ((h x hx).mp hh)
    · intro hx
      have hh := (mem_selectedFinset x).mp (hT hx)
      exact ⟨hh,(h x hh).mpr ((traceWitness_has T x).mpr hx)⟩
  · intro h x hx
    rw [traceWitness_has,← h,selectTrace_mem]
    simp [hx]

noncomputable def optionalVertices (H E : Finset V) : Finset V := by
  classical
  exact selectedFinset ell \ (H ∪ E)

noncomputable def conditionalFamilyFinset (F : VS → Prop) (H E : Finset V) : Finset VS :=
  familyFinset (fun A => F A ∧ H ⊆ selectTrace A ∧ Disjoint E (selectTrace A))

noncomputable def selectedFibre (F : VS → Prop) (T : Finset V) : Finset VS :=
  familyFinset (fun A => F A ∧ selectTrace A = T)

theorem conditionalFamilyFinset_partition (F : VS → Prop) (H E : Finset V)
    (_hH : H ⊆ selectedFinset ell) (hHE : Disjoint H E) :
    conditionalFamilyFinset F H E =
      (optionalVertices H E).powerset.biUnion (fun R => selectedFibre F (H ∪ R)) := by
  classical
  ext A
  rw [conditionalFamilyFinset,mem_familyFinset,Finset.mem_biUnion]
  constructor
  · rintro ⟨hF,hP,hE⟩
    let R := selectTrace A \ H
    have hR : R ⊆ optionalVertices H E := by
      intro x hx
      obtain ⟨hA,hN⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨selectTrace_sub A hA,fun hu =>
        (Finset.mem_union.mp hu).elim hN (fun he => Finset.disjoint_left.mp hE he hA)⟩
    refine ⟨R,Finset.mem_powerset.mpr hR,mem_familyFinset.mpr ⟨hF,?_⟩⟩
    exact (Finset.union_sdiff_of_subset hP).symm
  · rintro ⟨R,hR,hF⟩
    obtain ⟨hF,hEq⟩ := mem_familyFinset.mp hF
    refine ⟨hF,?_ ,?_⟩
    · rw [hEq]
      exact Finset.subset_union_left
    · apply Finset.disjoint_left.mpr
      intro x hxE hx
      rw [hEq] at hx
      rcases Finset.mem_union.mp hx with hxH|hxR
      · exact Finset.disjoint_left.mp hHE hxH hxE
      · exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hR hxR)).2
          (Finset.mem_union_right _ hxE)

theorem conditionalFamilyFinset_card (F : VS → Prop) (H E : Finset V)
    (hH : H ⊆ selectedFinset ell) (hHE : Disjoint H E) :
    (conditionalFamilyFinset F H E).card =
      ∑ R ∈ (optionalVertices H E).powerset, (selectedFibre F (H ∪ R)).card := by
  classical
  rw [conditionalFamilyFinset_partition F H E hH hHE,Finset.card_biUnion]
  intro R hR U hU hne
  apply Finset.disjoint_left.mpr
  intro A hRA hUA
  have he := (mem_familyFinset.mp hRA).2.symm.trans (mem_familyFinset.mp hUA).2
  have hN (X : Finset V) (hX : X ∈ (optionalVertices H E).powerset) :
      Disjoint X H := by
    apply Finset.disjoint_left.mpr
    intro x hX' hH'
    exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hX hX')).2 (Finset.mem_union_left _ hH')
  have hh : R = U := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ H ∪ U := he ▸ Finset.mem_union_right H hx
      exact (Finset.mem_union.mp hx').resolve_left (fun h => Finset.disjoint_left.mp (hN R hR) hx h)
    · intro hx
      have hx' : x ∈ H ∪ R := he.symm ▸ Finset.mem_union_right H hx
      exact (Finset.mem_union.mp hx').resolve_left (fun h => Finset.disjoint_left.mp (hN U hU) hx h)
  exact hne hh

theorem selectedFibre_as_odd (j : Fin m) (hj : ell j % 2 = 1) (r : ℕ)
    (T : Finset V) (hT : T ⊆ selectedFinset ell) :
    selectedFibre (ordinaryShift
      (ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell))
      (terminalSingle j hj) .centre) T =
        projectedOddTraceRank j hj (traceWitness T) (leftTrace (traceWitness T)) r := by
  ext A
  rw [selectedFibre,mem_familyFinset,mem_projectedOddTraceRank_selected,
    selectedTraceAgrees_witness_iff A T hT]

theorem selectedFibre_as_even (r : ℕ) (T : Finset V) (hT : T ⊆ selectedFinset ell) :
    selectedFibre (ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell)) T =
      projectedEvenTraceRank (traceWitness T) (leftTrace (traceWitness T)) r := by
  ext A
  rw [selectedFibre,mem_familyFinset,mem_projectedEvenTraceRank_selected,
    selectedTraceAgrees_witness_iff A T hT]

theorem traceWitness_no_hub {T : Finset V} (hT : T ⊆ selectedFinset ell) :
    ¬ Has (traceWitness T) .centre := by
  intro h
  have hh := (mem_selectedFinset _).mp (hT ((traceWitness_has _ _).mp h))
  exact ((selectedVertices_iff _).mp hh).2 rfl

theorem conditional_even_count_fibres (r : ℕ) (H E : Finset V)
    (hH : H ⊆ selectedFinset ell) (hHE : Disjoint H E) :
    (conditionalFamilyFinset
      (ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell)) H E).card =
      ∑ R ∈ (optionalVertices H E).powerset,
        (projectedEvenTraceRank (traceWitness (H ∪ R)) (leftTrace (traceWitness (H ∪ R))) r).card := by
  classical
  rw [conditionalFamilyFinset_card _ H E hH hHE]
  apply Finset.sum_congr rfl
  intro R hR
  congr 1
  apply selectedFibre_as_even
  exact Finset.union_subset hH ((Finset.mem_powerset.mp hR).trans (Finset.sdiff_subset))

theorem conditional_odd_count_fibres (j : Fin m) (hj : ell j % 2 = 1) (r : ℕ)
    (H E : Finset V) (hH : H ⊆ selectedFinset ell) (hHE : Disjoint H E) :
    (conditionalFamilyFinset (ordinaryShift
      (ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell))
      (terminalSingle j hj) .centre) H E).card =
        ∑ R ∈ (optionalVertices H E).powerset,
          (projectedOddTraceRank j hj (traceWitness (H ∪ R))
            (leftTrace (traceWitness (H ∪ R))) r).card := by
  classical
  rw [conditionalFamilyFinset_card _ H E hH hHE]
  apply Finset.sum_congr rfl
  intro R hR
  congr 1
  apply selectedFibre_as_odd
  exact Finset.union_subset hH ((Finset.mem_powerset.mp hR).trans (Finset.sdiff_subset))

#print axioms conditional_even_count_fibres
#print axioms conditional_odd_count_fibres

end General.Strict
