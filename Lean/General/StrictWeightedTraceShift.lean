module

/- SPDX-License-Identifier: MIT -/
public import General.StrictForwardShift
public import General.StrictShiftCore
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

noncomputable def familyWeight (w : VS → ℕ) (F : VS → Prop) : ℕ :=
  total (select (vertexSets ell).items F) w

theorem shift_weight_image {F : VS → Prop} {u v : V} (hn : u ≠ v) (w : VS → ℕ) :
    familyWeight w (ordinaryShift F u v) =
      total (select (vertexSets ell).items F) (fun A => w (movedSet F u v A)) := by
  classical
  let L := select (vertexSets ell).items F
  let R := select (vertexSets ell).items (ordinaryShift F u v)
  have hL : L.Nodup := nodup_select (vertexSets ell).nodup _
  have hR : R.Nodup := nodup_select (vertexSets ell).nodup _
  have hMap : (L.map (movedSet F u v)).Nodup := by
    apply nodup_map_on _ hL
    exact fun A hA B hB h => movedSet_inj_on hn (mem_select.mp hA).2 (mem_select.mp hB).2 h
  have hP : (L.map (movedSet F u v)).Perm R := by
    apply perm_of_mem_iff hMap hR
    intro A
    simp only [L,R,List.mem_map,mem_select,(vertexSets ell).full,true_and]
    exact (movedSet_image hn).symm
  change total R w = _
  rw [← total_perm hP,total_map]

theorem shift_weight_nondecrease {F : VS → Prop} {u v : V} (hn : u ≠ v) (w : VS → ℕ)
    (hW : ∀ A, Has A v → ¬ Has A u → w A ≤ w (exchange u v A)) :
    familyWeight w F ≤ familyWeight w (ordinaryShift F u v) := by
  classical
  rw [shift_weight_image hn]
  apply total_mono
  intro A _
  unfold movedSet
  split
  · rename_i h
    exact hW A h.2.1 h.1
  · exact Nat.le_refl _

theorem shift_positive_weight {F : VS → Prop} {u v : V} {w : VS → ℕ}
    (hF : ∀ A, F A → 0 < w A)
    (hW : ∀ A, Has A v → ¬ Has A u → w A ≤ w (exchange u v A)) :
    ∀ A, ordinaryShift F u v A → 0 < w A := by
  intro A hA
  rcases shift_origin hA with h|h
  · exact hF _ h
  · have h1 : 0 < w (exchange u v A) := hF _ h.2.2
    by_cases hn : u = v
    · subst v
      exact (h.2.1 h.1).elim
    · have h2 := hW (exchange u v A)
        ((exchange_has_right hn A).mpr h.1)
        (fun he => h.2.1 ((exchange_has_left A).mp he))
      rw [exchange_exchange hn] at h2
      exact Nat.lt_of_lt_of_le h1 h2

def StableAt (F : VS → Prop) (u v : V) : Prop :=
    ∀ A, F A → Has A v → ¬ Has A u → F (exchange u v A)

theorem shift_exhausts_source {F : VS → Prop} {u v : V} (hn : u ≠ v)
    (hMove : ∃ A, F A ∧ Has A v ∧ ¬ Has A u ∧ ¬ F (exchange u v A)) :
    familyWeight (fun A => indicator (Has A v)) (ordinaryShift F u v) <
      familyWeight (fun A => indicator (Has A v)) F := by
  classical
  rw [shift_weight_image hn]
  apply total_lt
  · intro A _
    unfold movedSet
    split
    · rename_i h
      simp [indicator,h.1,h.2.1,exchange_has_right hn]
    · exact Nat.le_refl _
  · obtain ⟨A,hA,hv,hu,he⟩ := hMove
    refine ⟨A,mem_select.mpr ⟨(vertexSets ell).full A,hA⟩,?_⟩
    unfold movedSet
    rw [ite_eq_left ⟨hu,hv,he⟩]
    simp [indicator,hv,hu,exchange_has_right hn]

theorem shift_stabilizes_tracked {v : V} {P : V → Prop} {F : VS → Prop} {w : VS → ℕ}
    (hv : ¬ P v)
    (hW : ∀ u, P u → ∀ A, Has A v → ¬ Has A u → w A ≤ w (exchange u v A))
    (hF : IntersectingOn F (fun _ => True))
    (hpos : ∀ A, F A → 0 < w A)
    {r : ℕ} (hRank : ∀ A, F A → card A ≤ r) :
    ∃ (G : VS → Prop) (us : List V), G = ordinaryShiftSequence F (us.map (·,v)) ∧
      (∀ u ∈ us, P u) ∧ IntersectingOn G (fun _ => True) ∧
      (∀ A, G A → 0 < w A) ∧ (∀ A, G A → card A ≤ r) ∧
      familyWeight w F ≤ familyWeight w G ∧ (∀ u, P u → StableAt G u v) := by
  classical
  induction hN : familyWeight (fun A => indicator (Has A v)) F
       using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    by_cases hStable : ∀ u, P u → StableAt F u v
    · exact ⟨F,[],rfl,by simp,hF,hpos,hRank,Nat.le_refl _,hStable⟩
    · have hm : ∃ u, P u ∧ ∃ A, F A ∧ Has A v ∧ ¬ Has A u ∧ ¬ F (exchange u v A) := by
        by_contra h
        apply hStable
        intro u hu A hA hvA huA
        by_contra hh
        exact h ⟨u,hu,A,hA,hvA,huA,hh⟩
      obtain ⟨u,hu,hMove⟩ := hm
      have hn : u ≠ v := fun he => hv (he ▸ hu)
      let F' := ordinaryShift F u v
      have hF' : IntersectingOn F' (fun _ => True) := shift_intersects_on hn trivial hF
      have hpos' : ∀ A, F' A → 0 < w A := shift_positive_weight hpos (hW u hu)
      have hRank' : ∀ A, F' A → card A ≤ r := by
        intro A ha
        obtain ⟨B,hB,rfl⟩ := (movedSet_image hn).mp ha
        rw [movedSet_card]
        exact hRank B hB
      have hμ : familyWeight (fun A => indicator (Has A v)) F' < n := by
        rw [← hN]
        exact shift_exhausts_source hn hMove
      obtain ⟨G,us,hGe,hus,hG,hGpos,hGr,hGrow,hGSt⟩ := ih _ hμ hF' hpos' hRank' rfl
      refine ⟨G,u::us,hGe,?_,hG,hGpos,hGr,Nat.le_trans (shift_weight_nondecrease hn w (hW u hu)) hGrow,hGSt⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hu
      · exact hus x hx

#print axioms shift_weight_nondecrease
#print axioms shift_stabilizes_tracked


open Finset

noncomputable def asFiniteSet (A : VS) : Finset V := ((vertices ell).items.filter A).toFinset

@[simp] theorem mem_asFiniteSet {A : VS} {x : V} : x ∈ asFiniteSet A ↔ Has A x := by
  simp [asFiniteSet, (vertices ell).full x,Has]

@[simp] theorem asFiniteSet_card (A : VS) : (asFiniteSet A).card = General.card A :=
  List.toFinset_card_of_nodup ((vertices ell).nodup.filter _)

/-- A stable trace family on the selected coordinates and the centre already
    intersects on the selected coordinates alone. -/
theorem stable_trace_intersects_selected {F : VS → Prop} {B : List V} {v : V} {r : ℕ}
    (hB : B.Nodup) (hLen : 2*r ≤ B.length) (hv : v ∉ B) (hI : Intersecting F)
    (hS : ∀ u ∈ B, StableAt F u v)
    (hRank : ∀ A, F A → General.card A ≤ r)
    (hScope : ∀ A, F A → ∀ x, Has A x → x ∈ B ∨ x = v) :
    IntersectingOn F (· ∈ B) := by
  classical
  intro A hA C hC
  obtain ⟨x,hxA,hxC⟩ := hI hA hC
  by_cases hx : x = v
  · subst x
    let U := (asFiniteSet A).erase v ∪ (asFiniteSet C).erase v
    have hsize : U.card < B.toFinset.card := by
      have h1 := Finset.card_union_le ((asFiniteSet A).erase v) ((asFiniteSet C).erase v)
      have heA : v ∈ asFiniteSet A := mem_asFiniteSet.mpr hxA
      have heC : v ∈ asFiniteSet C := mem_asFiniteSet.mpr hxC
      rw [Finset.card_erase_of_mem heA,Finset.card_erase_of_mem heC,asFiniteSet_card,asFiniteSet_card] at h1
      change U.card ≤ _ at h1
      rw [List.toFinset_card_of_nodup hB]
      have hlA : 0 < General.card A := by
        rw [← asFiniteSet_card]
        exact Finset.card_pos.mpr ⟨v,heA⟩
      have hlC : 0 < General.card C := by
        rw [← asFiniteSet_card]
        exact Finset.card_pos.mpr ⟨v,heC⟩
      have hl₁ := hRank A hA
      have hl₂ := hRank C hC
      omega
    have hex : ¬ B.toFinset ⊆ U := fun h => Nat.not_le_of_lt hsize (Finset.card_le_card h)
    obtain ⟨u,hu,hU⟩ := Finset.not_subset.mp hex
    rw [List.mem_toFinset] at hu
    have huv : u ≠ v := fun he => hv (he ▸ hu)
    have huA : ¬ Has A u := fun h => hU (Finset.mem_union_left _
      (Finset.mem_erase.mpr ⟨huv,mem_asFiniteSet.mpr h⟩))
    have huC : ¬ Has C u := fun h => hU (Finset.mem_union_right _
      (Finset.mem_erase.mpr ⟨huv,mem_asFiniteSet.mpr h⟩))
    have hA' := hS u hu A hA hxA huA
    obtain ⟨y,hyA,hyC⟩ := hI hA' hC
    have hyu : y ≠ u := fun he => huC (he ▸ hyC)
    have hyv : y ≠ v := fun he => huA ((exchange_has_right huv A).mp (he ▸ hyA))
    have hyB := (hScope C hC y hyC).resolve_right hyv
    exact ⟨y,hyB,(exchange_has_of_ne hyu hyv A).mp hyA,hyC⟩
  · exact ⟨x,(hScope A hA x hxA).resolve_right hx,hxA,hxC⟩

#print axioms stable_trace_intersects_selected

end General.Strict
