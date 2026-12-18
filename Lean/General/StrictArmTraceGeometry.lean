module

/- SPDX-License-Identifier: MIT -/
public import General.StrictConditionalFibrePartition

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

def armTag (x : V) : Option (Fin m) :=
  match x with | .centre => none | .arm i _ => some i

def traceOnArm (T : Finset V) (i : Fin m) : Finset V := T.filter (fun x => armTag x = some i)

theorem mem_traceOnArm {T : Finset V} {i : Fin m} {x : V} :
    x ∈ traceOnArm T i ↔ x ∈ T ∧ armTag x = some i :=
  Finset.mem_filter

theorem selected_left_or_single {x : V} (hx : x ∈ selectedVertices ell) :
    (∃ p : PairIndex ell, x = pairLeft p) ∨ ∃ (i : Fin m) (h : ell i % 2 = 1), x = terminalSingle i h := by
  classical
  by_cases hh : ∃ p : PairIndex ell, x = pairLeft p
  · exact Or.inl hh
  · have hL : loneCoordinate x := fun p => ⟨fun h => hh ⟨p,h⟩,
      fun h => selected_pair_right_absent p (h ▸ hx)⟩
    exact Or.inr (((loneCoordinate_iff x).mp hL).resolve_left ((selectedVertices_iff _).mp hx).2)

def leftOnArmEmb (i : Fin m) : Fin (ell i/2) ↪ V :=
  ⟨fun a => pairLeft ⟨i,a⟩,fun _a _b h => heq_iff_eq.mp (Sigma.ext_iff.mp (pairLeft_injective h)).2⟩

noncomputable def chosenSingle (S : VS) (i : Fin m) : Finset V := by
  classical
  exact if h : ell i % 2 = 1 then ({terminalSingle i h} : Finset V).filter (Has S) else ∅

theorem mem_chosenSingle (S : VS) (i : Fin m) (x : V) :
    x ∈ chosenSingle S i ↔ ∃ h : ell i % 2 = 1, x = terminalSingle i h ∧ Has S x := by
  classical
  unfold chosenSingle
  split
  · simp [*]
  · simp [*]

theorem traceOnArm_parts {T : Finset V} (hT : T ⊆ selectedFinset ell) (i : Fin m) :
    traceOnArm T i =
      ((leftTrace (traceWitness T) i).map (leftOnArmEmb i)) ∪ chosenSingle (traceWitness T) i := by
  classical
  ext x
  rw [mem_traceOnArm,Finset.mem_union,Finset.mem_map,mem_chosenSingle]
  constructor
  · rintro ⟨hx,ht⟩
    have hh := (mem_selectedFinset x).mp (hT hx)
    rcases selected_left_or_single hh with ⟨⟨j,a⟩,rfl⟩|⟨j,hj,rfl⟩
    · have hji : j = i := Option.some.inj ht
      subst j
      exact Or.inl ⟨a,(mem_leftTrace _ i a).mpr ((traceWitness_has _ _).mpr hx),rfl⟩
    · have hji : j = i := Option.some.inj ht
      subst j
      exact Or.inr ⟨hj,rfl,(traceWitness_has _ _).mpr hx⟩
  · rintro (⟨a,ha,rfl⟩|⟨hi,rfl,ht⟩)
    · exact ⟨(traceWitness_has _ _).mp ((mem_leftTrace _ i a).mp ha),rfl⟩
    · exact ⟨(traceWitness_has _ _).mp ht,rfl⟩

theorem traceOnArm_card_parts {T : Finset V} (hT : T ⊆ selectedFinset ell) (i : Fin m) :
    (traceOnArm T i).card = (leftTrace (traceWitness T) i).card + (chosenSingle (traceWitness T) i).card := by
  classical
  rw [traceOnArm_parts hT,Finset.card_union_of_disjoint,Finset.card_map]
  apply Finset.disjoint_left.mpr
  intro x hxL hxR
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hxL
  obtain ⟨hi,he,_⟩ := (mem_chosenSingle _ _ _).mp hxR
  exact (terminalSingle_lone i hi ⟨i,a⟩).1 he.symm

theorem chosenSingle_card (S : VS) (i : Fin m) :
    (chosenSingle S i).card = @ite ℕ (∃ h : ell i % 2 = 1, Has S (terminalSingle i h))
      (Classical.propDecidable _) 1 0 := by
  classical
  unfold chosenSingle
  split
  · rename_i hi
    by_cases hh : Has S (terminalSingle i hi) <;> simp [Finset.filter_singleton,hi,hh]
  · simp [*]

theorem traceOnArm_disjoint (T : Finset V) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (traceOnArm T i) (traceOnArm T j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hij (Option.some.inj ((mem_traceOnArm.mp hx).2.symm.trans (mem_traceOnArm.mp hy).2))

theorem traceOnArm_biUnion {T : Finset V} (hT : T ⊆ selectedFinset ell) :
    (Finset.univ : Finset (Fin m)).biUnion (traceOnArm T) = T := by
  classical
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i,_,hx⟩
    exact (mem_traceOnArm.mp hx).1
  · intro hx
    rcases selected_left_or_single ((mem_selectedFinset x).mp (hT hx)) with ⟨⟨i,a⟩,rfl⟩|⟨i,hi,rfl⟩
    · exact ⟨i,Finset.mem_univ _,mem_traceOnArm.mpr ⟨hx,rfl⟩⟩
    · exact ⟨i,Finset.mem_univ _,mem_traceOnArm.mpr ⟨hx,rfl⟩⟩

theorem traceOnArm_card_sum {T : Finset V} (hT : T ⊆ selectedFinset ell) :
    T.card = ∑ i, (traceOnArm T i).card := by
  classical
  rw [← traceOnArm_biUnion hT,Finset.card_biUnion]
  · congr 1
    funext i
    rw [traceOnArm_biUnion hT]
  · intro i _ j _ hne
    exact traceOnArm_disjoint _ hne

theorem selectedArm_finset (i : Fin m) :
    traceOnArm (selectedFinset ell) i = (selectedArm ell i).toFinset := by
  classical
  ext x
  rw [mem_traceOnArm,mem_selectedFinset,List.mem_toFinset,selectedVertices]
  constructor
  · rintro ⟨hx,ht⟩
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    have e : j = i := Option.some.inj ht
    subst j
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  · intro hx
    refine ⟨List.mem_flatMap.mpr ⟨i,mem_indices i,hx⟩,?_⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    rfl

theorem selectedArm_finset_card (i : Fin m) :
    (traceOnArm (selectedFinset ell) i).card = selectedWidth (ell i) := by
  classical
  have hn : (selectedArm ell i).Nodup := by
    unfold selectedArm
    apply nodup_map_on _ (nodup_indices _)
    intro a _ b _ he
    have hh := congrArg (fun x : V => match x with | .centre => 0 | .arm _ k => k.val) he
    change ell i - 1 - 2*a.val = ell i - 1 - 2*b.val at hh
    have ha := a.isLt
    have hb := b.isLt
    unfold selectedWidth at ha hb
    exact Fin.ext (by omega)
  rw [selectedArm_finset,List.toFinset_card_of_nodup hn,selectedArm,List.length_map,length_indices]

theorem traceWitness_card (T : Finset V) : card (traceWitness T) = T.card := by
  have he : asFiniteSet (traceWitness T) = T := by
    ext x
    simp
  rw [← asFiniteSet_card,he]

theorem traceWitness_no_right {T : Finset V} (hT : T ⊆ selectedFinset ell) :
    rightTrace (traceWitness T) = fun _ => ∅ := by
  classical
  funext i
  ext a
  rw [mem_rightTrace,traceWitness_has]
  simp only [Finset.notMem_empty,iff_false]
  intro hx
  exact selected_pair_right_absent ⟨i,a⟩ ((mem_selectedFinset _).mp (hT hx))

theorem traceWitness_offset {T : Finset V} (hT : T ⊆ selectedFinset ell) :
    traceOffset (traceWitness T) (leftTrace (traceWitness T)) = T.card := by
  classical
  let S := traceWitness T
  have hRe : traceSet S (leftTrace S) (rightTrace S) = S :=
    traceSet_of_loneAgrees (fun _ _ => Iff.rfl)
  have ho := traceSet_card S (leftTrace S) (rightTrace S)
  rw [hRe] at ho
  have hz : rightTrace S = fun _ => ∅ := traceWitness_no_right hT
  rw [hz] at ho
  simp only [Finset.card_empty,Finset.sum_const_zero,Nat.add_zero] at ho
  exact ho.symm.trans (traceWitness_card T)

theorem primaryLength_traceOnArm {T : Finset V} (hT : T ⊆ selectedFinset ell) (i : Fin m) :
    boundaryLength (leftTrace (traceWitness T)) (ArmBoundary (traceWitness T)) i =
      ((ell i/2 : ℕ) : ℤ) - (traceOnArm T i).card := by
  classical
  have hC := traceWitness_no_hub hT
  have hM : ArmBoundary (traceWitness T) i ↔
      ∃ h : ell i % 2 = 1, Has (traceWitness T) (terminalSingle i h) := by
    simp [ArmBoundary,hC]
  rw [boundaryLength,traceOnArm_card_parts hT,chosenSingle_card]
  by_cases hh : ArmBoundary (traceWitness T) i
  · rw [ite_eq_left hh,ite_eq_left (hM.mp hh)]
    push_cast
    ring
  · rw [ite_eq_right hh,ite_eq_right (fun h => hh (hM.mpr h))]
    simp

theorem oddSecondary_traceOnArm {T : Finset V} (hT : T ⊆ selectedFinset ell)
    (j : Fin m) (hj : ell j % 2 = 1) (hO : OtherSinglesAbsent (traceWitness T) j)
    (i : Fin m) :
    oddSecondaryLength (traceWitness T) (leftTrace (traceWitness T)) j hj i =
      ((ell i/2 : ℕ) : ℤ) - (traceOnArm T i).card -
        (if i = j ∨ ell i % 2 = 0 then 1 else 0) := by
  classical
  rw [oddSecondaryLength,traceOnArm_card_parts hT,chosenSingle_card]
  by_cases hh : i = j
  · subst i
    by_cases h : Has (traceWitness T) (terminalSingle j hj)
    · simp [hj,h]
      ring
    · simp [hj,h]
  · have hNo : ¬ ∃ h : ell i % 2 = 1, Has (traceWitness T) (terminalSingle i h) :=
      fun ⟨ho,ha⟩ => hO i hh ho ha
    simp only [ite_eq_right hh,ite_eq_right hNo,or_iff_right hh,add_zero]

#print axioms traceWitness_offset
#print axioms primaryLength_traceOnArm
#print axioms oddSecondary_traceOnArm

end General.Strict
