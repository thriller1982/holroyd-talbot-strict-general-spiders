module

/- SPDX-License-Identifier: MIT -/
public import General.StrictSelectedMarginals

@[expose] public section

namespace General.Strict

open PairSeat
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell
noncomputable local instance : DecidableEq VS := Classical.decEq _

theorem selectedTraceAgrees_addHub (S : VS) : SelectedTraceAgrees (addHub S) S :=
  fun x hx => addHub_has_off S ((selectedVertices_iff x).mp hx).2

theorem leftTrace_addHub (S : VS) : leftTrace (addHub S) = leftTrace S :=
  ((selectedTraceAgrees_iff _ _).mp (selectedTraceAgrees_addHub S)).1

theorem evenFibre_hub (hE : ∀ i, ell i % 2 = 0) (r : ℕ) (T : Finset V)
    (hT : T ⊆ selectedFinset ell) :
    selectedFibre (fun A => (TraceBranch.even hE).ambient r A ∧ Has A .centre) T =
      fixedTraceRank (addHub (traceWitness T)) (leftTrace (traceWitness T)) r := by
  ext A
  rw [selectedFibre,mem_familyFinset,mem_fixedTraceRank _ _ _
    (allEven_lone_compatible hE (addHub (traceWitness T)))]
  rw [← selectedTraceAgrees_witness_iff A T hT,selectedTraceAgrees_iff]
  constructor
  · rintro ⟨⟨hF,hHub⟩,hL,hS⟩
    refine ⟨hF,fun x hx => ?_,hL⟩
    by_cases h : x = .centre
    · subst x
      exact ⟨fun _ => addHub_has_centre _,fun _ => hHub⟩
    · exact (hS x hx h).trans (addHub_has_off _ h).symm
  · rintro ⟨hF,hS,hL⟩
    exact ⟨⟨hF,(hS _ centre_lone).mpr (addHub_has_centre _)⟩,
      hL,fun x hx he => (hS x hx).trans (addHub_has_off _ he)⟩

theorem evenFibre_noHub (hE : ∀ i, ell i % 2 = 0) (r : ℕ) (T : Finset V)
    (hT : T ⊆ selectedFinset ell) :
    selectedFibre (fun A => (TraceBranch.even hE).ambient r A ∧ ¬ Has A .centre) T =
      fixedTraceRank (traceWitness T) (leftTrace (traceWitness T)) r := by
  ext A
  rw [selectedFibre,mem_familyFinset,mem_fixedTraceRank _ _ _
    (allEven_lone_compatible hE (traceWitness T))]
  rw [← selectedTraceAgrees_witness_iff A T hT,selectedTraceAgrees_iff]
  have hc := traceWitness_no_hub hT
  constructor
  · rintro ⟨⟨hF,hHub⟩,hL,hS⟩
    refine ⟨hF,fun x hx => ?_,hL⟩
    by_cases h : x = .centre
    · subst x
      exact ⟨fun h => (hHub h).elim,fun h => (hc h).elim⟩
    · exact hS x hx h
  · rintro ⟨hF,hS,hL⟩
    exact ⟨⟨hF,fun hh => hc ((hS _ centre_lone).mp hh)⟩,hL,fun x hx _ => hS x hx⟩

theorem evenFibre_move_le (hE : ∀ i, ell i % 2 = 0) (r : ℕ)
    (p : PairIndex ell) (T : Finset V) (hT : T ⊆ selectedFinset ell)
    (hp : pairLeft p ∉ T) :
    (selectedFibre (fun A => (TraceBranch.even hE).ambient r A ∧ Has A .centre) T).card ≤
    (selectedFibre (fun A => (TraceBranch.even hE).ambient r A ∧ ¬ Has A .centre)
      (insert (pairLeft p) T)).card := by
  classical
  rw [evenFibre_hub hE r T hT,evenFibre_noHub hE r _
    (Finset.insert_subset_iff.mpr ⟨(mem_selectedFinset _).mpr (selected_pair_left p), hT⟩)]
  let S := addHub (traceWitness T)
  let U := traceWitness (insert (pairLeft p) T)
  have he : exchange (pairLeft p) .centre S = U := by
    apply vertexSet_ext
    intro x
    by_cases hu : x = pairLeft p
    · subst x
      rw [exchange_has_left,traceWitness_has]
      exact ⟨fun _ => Finset.mem_insert_self _ _,fun _ => addHub_has_centre _⟩
    by_cases hv : x = .centre
    · subst x
      rw [exchange_has_right (pairLeft_ne_centre p),
        addHub_has_off (traceWitness T) (pairLeft_ne_centre p),traceWitness_has,traceWitness_has]
      have hc := traceWitness_no_hub hT
      exact ⟨fun h => (hp h).elim,fun h =>
        ((Finset.mem_insert.mp h).elim (pairLeft_ne_centre p ∘ Eq.symm)
          (fun h => hc ((traceWitness_has T _).mpr h))).elim⟩
    rw [exchange_has_of_ne hu hv,addHub_has_off _ hv,traceWitness_has,traceWitness_has]
    simp [hu]
  have hpS : ¬ Has S (pairLeft p) := fun h =>
    hp ((traceWitness_has _ _).mp ((addHub_has_off _ (pairLeft_ne_centre p)).mp h))
  have hh := evenTraceWeight_exchange hE r p S (addHub_has_centre _) hpS
  unfold evenTraceWeight at hh
  rw [he,leftTrace_addHub] at hh
  exact hh

theorem familyFinset_split_has (F : VS → Prop) (x : V) :
    (familyFinset F).card =
      (familyFinset (fun A => F A ∧ ¬ Has A x)).card +
      (familyFinset (fun A => F A ∧ Has A x)).card := by
  classical
  have he : familyFinset F =
      familyFinset (fun A => F A ∧ ¬ Has A x) ∪ familyFinset (fun A => F A ∧ Has A x) := by
    ext A
    simp only [mem_familyFinset,Finset.mem_union]
    tauto
  rw [he,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro A hN hY
  exact (mem_familyFinset.mp hN).2 (mem_familyFinset.mp hY).2

theorem evenHub_marginal_le_left (hE : ∀ i, ell i % 2 = 0) (r : ℕ) (p : PairIndex ell) :
    marginalCount ((TraceBranch.even hE).ambient r) .centre ≤
      marginalCount ((TraceBranch.even hE).ambient r) (pairLeft p) := by
  classical
  let F := (TraceBranch.even hE).ambient r
  let x := pairLeft p
  let O := selectedFinset ell \ ({x} : Finset V)
  have hx : x ∈ selectedVertices ell := selected_pair_left p
  have hxs : ({x} : Finset V) ⊆ selectedFinset ell := Finset.singleton_subset_iff.mpr ((mem_selectedFinset x).mpr hx)
  have hC1 : familyFinset (fun A => (F A ∧ Has A .centre) ∧ ¬ Has A x) =
      conditionalFamilyFinset (fun A => F A ∧ Has A .centre) ∅ {x} := by
    ext A
    simp [conditionalFamilyFinset,selectTrace_mem,hx]
  have hC2 : familyFinset (fun A => (F A ∧ Has A x) ∧ ¬ Has A .centre) =
      conditionalFamilyFinset (fun A => F A ∧ ¬ Has A .centre) {x} ∅ := by
    ext A
    simp [conditionalFamilyFinset,selectTrace_mem,hx,and_left_comm,and_comm]
  unfold marginalCount
  rw [← familyFinset_card,← familyFinset_card]
  change (familyFinset (fun A => F A ∧ Has A .centre)).card ≤
    (familyFinset (fun A => F A ∧ Has A x)).card
  conv_lhs => rw [familyFinset_split_has _ x]
  conv_rhs => rw [familyFinset_split_has _ (.centre : V)]
  rw [hC1,hC2,conditionalFamilyFinset_card _ ∅ {x} (Finset.empty_subset _) (by simp),
    conditionalFamilyFinset_card _ {x} ∅ hxs (by simp)]
  have he : familyFinset (fun A => (F A ∧ Has A x) ∧ Has A .centre) =
      familyFinset (fun A => (F A ∧ Has A .centre) ∧ Has A x) := by
    ext A
    simp only [mem_familyFinset]
    tauto
  rw [he]
  apply Nat.add_le_add_right
  have hO1 : optionalVertices (∅ : Finset V) {x} = O := by simp [optionalVertices,O]
  have hO2 : optionalVertices ({x} : Finset V) ∅ = O := by simp [optionalVertices,O]
  rw [hO1,hO2]
  apply Finset.sum_le_sum
  intro T hT
  rw [Finset.empty_union,Finset.singleton_union]
  have hT' := Finset.mem_powerset.mp hT
  exact evenFibre_move_le hE r p T (hT'.trans Finset.sdiff_subset)
    (fun h => (Finset.mem_sdiff.mp (hT' h)).2 (Finset.mem_singleton_self x))

theorem even_all_coord_dominated (hE : ∀ i, ell i % 2 = 0) (r : ℕ) (p : PairIndex ell) (x : V) :
    let D := (TraceBranch.even hE).ambient r
    ∃ y ∈ selectedVertices ell, marginalCount D x ≤ marginalCount D y := by
  classical
  by_cases hx : x ∈ selectedVertices ell
  · exact ⟨x,hx,Nat.le_refl _⟩
  by_cases hc : x = .centre
  · subst x
    exact ⟨pairLeft p,selected_pair_left p,evenHub_marginal_le_left hE r p⟩
  have hn : ¬ leftOrCentre x := fun h => hx ((selectedVertices_iff x).mpr ⟨h,hc⟩)
  obtain ⟨q,rfl⟩ := missing_retained_is_right hn
  exact ⟨pairLeft q,selected_pair_left q,spider_marginal_right_le_left _ q⟩

#print axioms evenHub_marginal_le_left
#print axioms even_all_coord_dominated

end General.Strict
