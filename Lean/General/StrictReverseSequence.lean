module

/- SPDX-License-Identifier: MIT -/
public import General.StrictForwardShift
public import General.StrictBridge

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

def AmbientStar (D : VS → Prop) (i : V) (A : VS) : Prop := D A ∧ Has A i

theorem shift_commutes_with_invariant {F R : VS → Prop} {u v : V}
    (h : ∀ A, R (exchange u v A) ↔ R A) {A : VS} :
    ordinaryShift (fun X => F X ∧ R X) u v A ↔ ordinaryShift F u v A ∧ R A := by
  unfold ordinaryShift
  dsimp only
  rw [h A]
  grind

theorem shift_commutes_with_star (D : VS → Prop) {u v i : V}
    (hi : i ≠ u ∧ i ≠ v) :
    ordinaryShift (AmbientStar D i) u v = AmbientStar (ordinaryShift D u v) i := by
  funext A
  apply propext
  exact shift_commutes_with_invariant (fun X => exchange_has_of_ne hi.1 hi.2 X)

theorem ordinaryShift_has_old {F : VS → Prop} {u v : V} {A : VS}
    (hA : F A) (hv : ¬ Has A v) : ordinaryShift F u v A := by
  by_cases hu : Has A u <;> simp [ordinaryShift,hA,hv,hu]

theorem shiftSequence_has_pure {xs : List (V × V)} {F : VS → Prop} {A : VS}
    (hA : F A) (h : ∀ p ∈ xs, ¬ Has A p.2) : ordinaryShiftSequence F xs A := by
  induction xs generalizing F with
  | nil => exact hA
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    exact ih (ordinaryShift_has_old hA (h _ List.mem_cons_self))
      (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem shiftSequence_subfamily {F D : VS → Prop} (xs : List (V × V))
    (h : ∀ A, F A → D A) : ∀ A, ordinaryShiftSequence F xs A → ordinaryShiftSequence D xs A := by
  induction xs generalizing F D with
  | nil => exact h
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    exact ih (ordinaryShift_mono h u v)

theorem shiftSequence_star_card {D : VS → Prop} (xs : List (V × V)) (i : V)
    (hneq : ∀ p ∈ xs, p.1 ≠ p.2)
    (hi : ∀ p ∈ xs, i ≠ p.1 ∧ i ≠ p.2) :
    familyCard (AmbientStar (ordinaryShiftSequence D xs) i) = familyCard (AmbientStar D i) := by
  induction xs generalizing D with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    rw [ordinaryShiftSequence,
      ih (fun q hq => hneq q (List.mem_cons_of_mem _ hq)) (fun q hq => hi q (List.mem_cons_of_mem _ hq))]
    rw [← shift_commutes_with_star D (hi _ List.mem_cons_self),
      ordinaryShift_preserves_size (hneq _ List.mem_cons_self)]

theorem saturate_family {F G : VS → Prop} (hsub : ∀ A, F A → G A)
    (hcard : familyCard G ≤ familyCard F) : ∀ A, G A → F A := by
  classical
  intro A hA
  by_contra h
  have hlt : familyCard F < familyCard G := by
    unfold familyCard count
    apply total_lt
    · intro X _
      by_cases hx : F X
      · simp [indicator,hx,hsub X hx]
      · simp [indicator,hx]
    · exact ⟨A,(vertexSets ell).full A,by simp [indicator,hA,h]⟩
  omega

/-- Reverse a schedule of pairwise disjoint shifts. If the original ambient
    family contains all pure rank sets on B, the last saturated star has a
    common point already before any shift. Only the abstract saturation
    premises remain; the reversal is not an additional counting assumption. -/
theorem reverse_saturated_schedule (xs : List (V × V)) {F D : VS → Prop}
    {B : List V} {k : ℕ}
    (hB : B.Nodup) (hSize : 2*k+2 ≤ B.length)
    (hdis : xs.Pairwise ShiftEndpointsDisjoint) (hneq : ∀ p ∈ xs, p.1 ≠ p.2)
    (hT : ∀ p ∈ xs, p.1 ∈ B) (hS : ∀ p ∈ xs, p.2 ∉ B)
    (hF : ∀ A, F A → D A) (hRank : ∀ A, F A → card A = k+1) (hI : Intersecting F)
    (hPure : ∀ A, card A = k+1 → (∀ x, Has A x → x∈B) → D A)
    (i : V) (hi : i ∈ B)
    (hFinalCommon : ∀ A, ordinaryShiftSequence F xs A → Has A i)
    (hFinalCard : familyCard (AmbientStar (ordinaryShiftSequence D xs) i) ≤ familyCard F) :
    ∃ j, (j=i ∨ ∃ p ∈ xs, j=p.1 ∨ j=p.2) ∧ ∀ A, F A → Has A j := by
  classical
  induction xs generalizing F D with
  | nil => exact ⟨i,Or.inl rfl,hFinalCommon⟩
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp hdis
    have hmem : (u,v) ∈ (u,v)::xs := List.mem_cons_self
    have hn := hneq _ hmem
    let F' := ordinaryShift F u v
    let D' := ordinaryShift D u v
    have hF' : ∀ A, F' A → D' A := ordinaryShift_mono hF u v
    have hRank' : ∀ A, F' A → card A = k+1 := by
      intro A ha
      obtain ⟨X,hX,rfl⟩ := (movedSet_image hn).mp ha
      rw [movedSet_card,hRank X hX]
    have hI' : Intersecting F' := by
      have h0 : IntersectingOn F (fun _ => True) := by
        intro A ha B hb
        obtain ⟨x,hx,hy⟩ := hI ha hb
        exact ⟨x,trivial,hx,hy⟩
      have h1 := shift_intersects_on hn trivial h0
      intro A B ha hb
      obtain ⟨x,_,hx,hy⟩ := h1 A ha B hb
      exact ⟨x,hx,hy⟩
    have hPure' (A : VS) (hA : card A=k+1) (hAB : ∀ x, Has A x → x ∈ B) : D' A :=
      ordinaryShift_has_old (hPure _ hA hAB) (fun hv => hS _ hmem (hAB _ hv))
    have hCard' : familyCard (AmbientStar (ordinaryShiftSequence D' xs) i) ≤ familyCard F' := by
      rw [ordinaryShift_preserves_size hn]
      exact hFinalCard
    obtain ⟨j,hJ,hcom⟩ := ih ht (fun p hp => hneq _ (List.mem_cons_of_mem _ hp))
      (fun p hp => hT _ (List.mem_cons_of_mem _ hp)) (fun p hp => hS _ (List.mem_cons_of_mem _ hp))
      hF' hRank' hI' hPure' hFinalCommon hCard'
    by_cases hj : j = u
    · have hiu : i = u := by
        rcases hJ with hj' | ⟨p,hp,he⟩
        · exact hj'.symm.trans hj
        · have hdp := hd p hp
          rcases he with he | he
          · exact (hdp.1 (hj.symm.trans he)).elim
          · exact (hdp.2.1 (hj.symm.trans he)).elim
      subst j
      subst i
      have hcards : familyCard (AmbientStar D' u) ≤ familyCard F' := by
        rw [← shiftSequence_star_card xs u (fun p hp => hneq _ (List.mem_cons_of_mem _ hp))
          (fun p hp => ⟨(hd p hp).1,(hd p hp).2.1⟩)]
        exact hCard'
      have hSat : ∀ A, AmbientStar D' u A → F' A :=
        saturate_family (fun A hA => ⟨hF' A hA,hcom A hA⟩) hcards
      let U := B.erase u
      have hnu : u ∉ U := hB.not_mem_erase
      have hnv : v ∉ U := fun hv => hS _ hmem (List.mem_of_mem_erase hv)
      have hU : U.Nodup := hB.erase _
      have hlen : U.length = B.length-1 := List.length_erase_of_mem hi
      have hs : 2*k+1 ≤ U.length := by omega
      have hTail (S) (hS' : PureTail U k S) : F' (adjoin u S) := by
        have huS : u ∉ S := fun h => hnu (hS'.2.2 _ h)
        apply hSat
        refine ⟨hPure' _ ((card_adjoin hS'.1 huS).trans (congrArg (·+1) hS'.2.1)) ?_,
          (adjoin_has _ _ _).mpr (Or.inl rfl)⟩
        intro x hx
        rcases (adjoin_has _ _ _).mp hx with rfl | hx
        · exact hi
        · exact List.mem_of_mem_erase (hS'.2.2 _ hx)
      rcases reverse_ordinary_shift_common hn hU hnu hnv hs hRank hI hcom hTail with h | h
      · exact ⟨u,Or.inl rfl,h⟩
      · exact ⟨v,Or.inr ⟨(u,v),hmem,Or.inr rfl⟩,h⟩
    · refine ⟨j,?_,common_of_shift_not_target hn hj hcom⟩
      rcases hJ with h | ⟨p,hp,hq⟩
      · exact Or.inl h
      · exact Or.inr ⟨p,List.mem_cons_of_mem _ hp,hq⟩

#print axioms reverse_saturated_schedule

end General.Strict
