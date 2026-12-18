module

/- SPDX-License-Identifier: MIT -/
public import General.StrictReverseSequence
public import General.StrictWeightedTraceShift

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

theorem weightedTraceSequence_nondecrease (xs : List (V × V)) {F : VS → Prop} {w : VS → ℕ}
    (hneq : ∀ p ∈ xs, p.1 ≠ p.2)
    (hW : ∀ p ∈ xs, ∀ A, Has A p.2 → ¬ Has A p.1 → w A ≤ w (exchange p.1 p.2 A)) :
    familyWeight w F ≤ familyWeight w (ordinaryShiftSequence F xs) := by
  induction xs generalizing F with
  | nil => exact Nat.le_refl _
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    exact Nat.le_trans (shift_weight_nondecrease (hneq _ List.mem_cons_self) w
      (hW _ List.mem_cons_self))
      (ih (fun p hp => hneq _ (List.mem_cons_of_mem _ hp))
        (fun p hp => hW _ (List.mem_cons_of_mem _ hp)))

/-- In a trace sequence with one source (the hub) and nondecreasing weights,
    saturation plus reversal gives a common selected point or the hub. -/
theorem reverse_weighted_trace_sequence (us : List V) {F : VS → Prop} {w : VS → ℕ}
    {B : List V} {k : ℕ} {v i : V}
    (hB : B.Nodup) (hSize : 2*k+2 ≤ B.length) (hv : v ∉ B) (hi : i ∈ B)
    (hT : ∀ u ∈ us, u ∈ B)
    (hW : ∀ u ∈ us, ∀ A, Has A v → ¬ Has A u → w A ≤ w (exchange u v A))
    (hRank : ∀ A, F A → card A ≤ k+1) (hI : Intersecting F)
    (hPure : ∀ S, PureTail (B.erase i) k S → 0 < w (adjoin i S))
    (hCommon : ∀ A, ordinaryShiftSequence F (us.map (·,v)) A → Has A i)
    (hEq : familyWeight w (ordinaryShiftSequence F (us.map (·,v))) = familyWeight w F)
    (hCap : familyWeight w (fun A => Has A i) ≤ familyWeight w F) :
    (∀ A, F A → Has A i) ∨ ∀ A, F A → Has A v := by
  classical
  induction us generalizing F with
  | nil => exact Or.inl hCommon
  | cons u us ih =>
    let F' := ordinaryShift F u v
    have hu : u ∈ B := hT _ List.mem_cons_self
    have hn : u ≠ v := fun he => hv (he ▸ hu)
    have hw := hW _ List.mem_cons_self
    have hRank' : ∀ A, F' A → card A ≤ k+1 := by
      intro A ha
      obtain ⟨X,hX,rfl⟩ := (movedSet_image hn).mp ha
      rw [movedSet_card]
      exact hRank X hX
    have hI' : Intersecting F' := by
      have h0 : IntersectingOn F (fun _ => True) := by
        intro A ha B hb
        obtain ⟨x,hx,hy⟩ := hI ha hb
        exact ⟨x,trivial,hx,hy⟩
      have h1 := shift_intersects_on hn trivial h0
      intro A B ha hb
      obtain ⟨x,_,hx,hy⟩ := h1 A ha B hb
      exact ⟨x,hx,hy⟩
    have hTailN : ∀ p ∈ us.map (·,v), p.1 ≠ p.2 := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      intro he
      change x = v at he
      exact hv (he ▸ hT x (List.mem_cons_of_mem _ hx))
    have hTailW : ∀ p ∈ us.map (·,v), ∀ A, Has A p.2 → ¬ Has A p.1 → w A ≤ w (exchange p.1 p.2 A) := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact hW x (List.mem_cons_of_mem _ hx)
    have hl := shift_weight_nondecrease (F:=F) hn w hw
    have ht := weightedTraceSequence_nondecrease (F:=F') (w:=w) _ hTailN hTailW
    change familyWeight w (ordinaryShiftSequence F' (us.map (·,v))) = familyWeight w F at hEq
    have hMidF : familyWeight w F' = familyWeight w F :=
      Nat.le_antisymm (hEq ▸ ht) hl
    have hEq' : familyWeight w (ordinaryShiftSequence F' (us.map (·,v))) = familyWeight w F' :=
      hEq.trans hMidF.symm
    have hCap' := hCap
    rw [← hMidF] at hCap'
    rcases ih (fun x hx => hT x (List.mem_cons_of_mem _ hx))
        (fun x hx => hW x (List.mem_cons_of_mem _ hx)) hRank' hI' hCommon hEq' hCap' with h | h
    · by_cases he : i = u
      · subst i
        let U := B.erase u
        have hU : U.Nodup := hB.erase _
        have hnu : u ∉ U := hB.not_mem_erase
        have hnv : v ∉ U := fun h => hv (List.mem_of_mem_erase h)
        have hlen : U.length = B.length-1 := List.length_erase_of_mem hi
        have hs : 2*k+1 ≤ U.length := by omega
        have hSub : ∀ A ∈ (vertexSets ell).items, F' A → Has A u := fun A _ ha => h A ha
        have hLe : familyWeight w F' ≤ familyWeight w (fun A => Has A u) := by
          unfold familyWeight
          rw [total_select,total_select]
          apply total_mono
          intro A _
          by_cases ha : F' A
          · simp [indicator,ha,h A ha]
          · simp [indicator,ha]
        have hSat : familyWeight w F' = familyWeight w (fun A => Has A u) := Nat.le_antisymm hLe hCap'
        have hp : ∀ S, PureTail U k S → F' (adjoin u S) := by
          intro S hS
          exact positive_member_of_weight_eq hSub hSat ((vertexSets ell).full _)
            ((adjoin_has _ _ _).mpr (Or.inl rfl)) (hPure S hS)
        exact reverse_bounded_shift_common hn hU hnu hnv hs hRank hI h hp
      · exact Or.inl (common_of_shift_not_target hn he h)
    · exact Or.inr (common_of_shift_not_target hn hn.symm h)

#print axioms reverse_weighted_trace_sequence

end General.Strict
