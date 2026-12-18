module

/- SPDX-License-Identifier: MIT -/
public import General.StrictFinalOdd

@[expose] public section

namespace General.Strict

open PairSeat
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell
noncomputable local instance : DecidableEq VS := Classical.decEq _

def ScopeEven (A : VS) : Prop := ∀ x, Has A x → leftOrCentre x

noncomputable def evenProject (A : VS) : VS := ofPredicate (fun x => Has A x ∧ leftOrCentre x)

theorem evenProject_has (A : VS) (x : V) : Has (evenProject A) x ↔ Has A x ∧ leftOrCentre x :=
  ofPredicate_has _ _

theorem evenProject_scope (A : VS) : ScopeEven (evenProject A) :=
  fun x h => ((evenProject_has A x).mp h).2

theorem evenProject_card_le (A : VS) : card (evenProject A) ≤ card A := by
  rw [← asFiniteSet_card,← asFiniteSet_card]
  apply Finset.card_le_card
  intro x hx
  exact mem_asFiniteSet.mpr ((evenProject_has A x).mp (mem_asFiniteSet.mp hx)).1

theorem evenProject_trace (A : VS) : selectTrace (evenProject A) = selectTrace A := by
  ext x
  rw [selectTrace_mem,selectTrace_mem,evenProject_has]
  exact ⟨fun ⟨hb,ha,_⟩ => ⟨hb,ha⟩,
    fun ⟨hb,ha⟩ => ⟨hb,ha,((selectedVertices_iff x).mp hb).1⟩⟩

theorem leftTrace_evenProject (A : VS) : leftTrace (evenProject A) = leftTrace A := by
  funext i
  ext a
  rw [mem_leftTrace,mem_leftTrace,evenProject_has]
  exact ⟨And.left,fun h => ⟨h,pairLeft_retained _⟩⟩

theorem lone_evenProject (A : VS) : LoneAgrees (evenProject A) A := by
  intro x hx
  rw [evenProject_has]
  have h : leftOrCentre x := by
    rcases (loneCoordinate_iff x).mp hx with rfl|⟨j,hj,rfl⟩
    · trivial
    · exact ((selectedVertices_iff _).mp (terminalSingle_selected j hj)).1
  exact ⟨And.left,fun hh => ⟨hh,h⟩⟩

theorem evenProject_eq_iff {S A : VS} (hS : ScopeEven S) :
    evenProject A = S ↔ leftTrace A = leftTrace S ∧ LoneAgrees A S := by
  classical
  constructor
  · intro h
    rw [← h,leftTrace_evenProject]
    exact ⟨rfl,fun x hx => (lone_evenProject A x hx).symm⟩
  · rintro ⟨hL,hS'⟩
    apply vertexSet_ext
    intro x
    rw [evenProject_has]
    by_cases hLeft : ∃ p, x = pairLeft p
    · obtain ⟨⟨i,a⟩,rfl⟩ := hLeft
      rw [← mem_leftTrace A,← mem_leftTrace S,hL]
      exact ⟨And.left,fun h => ⟨h,pairLeft_retained _⟩⟩
    by_cases hRight : ∃ p, x = pairRight p
    · obtain ⟨p,rfl⟩ := hRight
      have hh := pairRight_not_retained p
      exact ⟨fun h => (hh h.2).elim,fun h => (hh (hS _ h)).elim⟩
    · have hLone : loneCoordinate x :=
        fun p => ⟨fun h => hLeft ⟨p,h⟩,fun h => hRight ⟨p,h⟩⟩
      exact ⟨fun h => (hS' x hLone).mp h.1,fun h => ⟨(hS' x hLone).mpr h,hS x h⟩⟩

theorem evenProject_eq_self {A : VS} (h : ScopeEven A) : evenProject A = A :=
  (evenProject_eq_iff h).mpr ⟨rfl,fun _ _ => Iff.rfl⟩

noncomputable def scopedEvenWeight (r : ℕ) (S : VS) : ℕ := by
  classical
  exact if ScopeEven S then evenTraceWeight r S else 0

theorem scopedEvenWeight_eq_fibre (hE : ∀ i, ell i % 2 = 0) (r : ℕ) (S : VS) :
    scopedEvenWeight r S =
      familyCard (fun A => (TraceBranch.even hE).ambient r A ∧ evenProject A = S) := by
  classical
  by_cases hh : ScopeEven S
  · rw [scopedEvenWeight,ite_eq_left hh,evenTraceWeight,← familyFinset_card]
    congr 1
    ext A
    rw [mem_fixedTraceRank _ _ _ (allEven_lone_compatible hE S),mem_familyFinset,evenProject_eq_iff hh]
    tauto
  · rw [scopedEvenWeight,ite_eq_right hh,← familyFinset_card]
    have hF : familyFinset (fun A => (TraceBranch.even hE).ambient r A ∧ evenProject A = S) = ∅ := by
      ext A
      simp only [mem_familyFinset,Finset.notMem_empty,iff_false]
      rintro ⟨_,rfl⟩
      exact hh (evenProject_scope A)
    rw [hF,Finset.card_empty]

theorem scopedEvenWeight_positive (hE : ∀ i, ell i % 2 = 0) (r : ℕ) {A : VS}
    (hA : (TraceBranch.even hE).ambient r A) : 0 < scopedEvenWeight r (evenProject A) := by
  rw [scopedEvenWeight_eq_fibre hE,← familyFinset_card]
  exact Finset.card_pos.mpr ⟨A,mem_familyFinset.mpr ⟨hA,rfl⟩⟩

theorem scope_exchange_to_left (p : PairIndex ell) {A : VS} (hA : ScopeEven A) :
    ScopeEven (exchange (pairLeft p) .centre A) := by
  classical
  intro x hx
  by_cases h : x = pairLeft p
  · subst x
    exact pairLeft_retained p
  by_cases hc : x = .centre
  · subst x
    trivial
  exact hA x ((exchange_has_of_ne h hc A).mp hx)

theorem scopedEvenWeight_exchange (hE : ∀ i, ell i % 2 = 0) (r : ℕ)
    (p : PairIndex ell) (S : VS) (hS : Has S .centre) (hp : ¬ Has S (pairLeft p)) :
    scopedEvenWeight r S ≤ scopedEvenWeight r (exchange (pairLeft p) .centre S) := by
  classical
  unfold scopedEvenWeight
  by_cases hh : ScopeEven S
  · rw [ite_eq_left hh,ite_eq_left (scope_exchange_to_left p hh)]
    exact evenTraceWeight_exchange hE r p S hS hp
  · rw [ite_eq_right hh]
    exact Nat.zero_le _

theorem familyWeight_finset_sum (w : VS → ℕ) (F : VS → Prop) :
    familyWeight w F = ∑ A ∈ familyFinset F, w A := by
  classical
  have hh (L : List VS) (hN : L.Nodup) : total L w = ∑ A ∈ L.toFinset, w A := by
    induction L with
    | nil => simp [total]
    | cons A L ih =>
      have h := List.nodup_cons.mp hN
      rw [total_cons,ih h.2,List.toFinset_cons,Finset.sum_insert (by simpa using h.1)]
  exact hh _ (nodup_select (vertexSets ell).nodup _)

theorem scopedEvenWeight_family_eq_count (hE : ∀ i, ell i % 2 = 0) (r : ℕ) (G : VS → Prop) :
    familyWeight (scopedEvenWeight r) G =
      familyCard (fun A => (TraceBranch.even hE).ambient r A ∧ G (evenProject A)) := by
  classical
  let D := (TraceBranch.even hE).ambient r
  let C := fun S => familyFinset (fun A => D A ∧ evenProject A = S)
  have he : (familyFinset G).biUnion C = familyFinset (fun A => D A ∧ G (evenProject A)) := by
    ext A
    rw [Finset.mem_biUnion,mem_familyFinset]
    constructor
    · rintro ⟨S,hS,hA⟩
      obtain ⟨hD,rfl⟩ := mem_familyFinset.mp hA
      exact ⟨hD,mem_familyFinset.mp hS⟩
    · rintro ⟨hD,hG⟩
      exact ⟨evenProject A,mem_familyFinset.mpr hG,mem_familyFinset.mpr ⟨hD,rfl⟩⟩
  have hd : (familyFinset G : Set VS).PairwiseDisjoint C := by
    intro S _ T _ hST
    apply Finset.disjoint_left.mpr
    intro A hS hT
    exact hST ((mem_familyFinset.mp hS).2.symm.trans (mem_familyFinset.mp hT).2)
  rw [familyWeight_finset_sum,← familyFinset_card,← he,Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro S _
  rw [scopedEvenWeight_eq_fibre hE,← familyFinset_card]

theorem scopedEvenWeight_star (hE : ∀ i, ell i % 2 = 0) (r : ℕ) {x : V}
    (hx : leftOrCentre x) :
    familyWeight (scopedEvenWeight r) (fun S => Has S x) =
      marginalCount ((TraceBranch.even hE).ambient r) x := by
  rw [scopedEvenWeight_family_eq_count hE,marginalCount]
  congr 1
  funext A
  exact propext (and_congr_right (fun _ => (evenProject_has A x).trans (and_iff_left hx)))

theorem selected_allEven_pair (hE : ∀ i, ell i % 2 = 0) {x : V}
    (hx : x ∈ selectedVertices ell) : ∃ p, x = pairLeft p := by
  rcases selected_left_or_single hx with h|⟨j,hj,_⟩
  · exact h
  · have := hE j
    omega

theorem scopedEvenWeight_exchange_selected (hE : ∀ i, ell i % 2 = 0) (r : ℕ) {u : V}
    (hu : u ∈ selectedVertices ell) (S : VS) (hS : Has S .centre) (hp : ¬ Has S u) :
    scopedEvenWeight r S ≤ scopedEvenWeight r (exchange u .centre S) := by
  obtain ⟨p,rfl⟩ := selected_allEven_pair hE hu
  exact scopedEvenWeight_exchange hE r p S hS hp

#print axioms scopedEvenWeight_family_eq_count
#print axioms scopedEvenWeight_exchange_selected

end General.Strict
