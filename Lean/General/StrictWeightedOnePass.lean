module

/- SPDX-License-Identifier: MIT -/
public import General.StrictWeightedTraceShift

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

theorem stableAt_after_own_shift {F : VS → Prop} {u v : V} (hn : u ≠ v) :
    StableAt (ordinaryShift F u v) u v := by
  intro A hA hv hu
  have h : F A := by
    rcases shift_origin hA with hh|hh
    · exact hh
    · exact (hh.2.1 hv).elim
  have h1 := (exchange_has_left (u:=u) (v:=v) A).mpr hv
  have h2 := fun hx => hu ((exchange_has_right hn A).mp hx)
  exact Or.inr (Or.inl ⟨h1,h2,Or.inr (by simpa only [exchange_exchange hn] using h)⟩)

theorem stableAt_persists {F : VS → Prop} {u u' v : V}
    (h : StableAt F u v) (hn : u ≠ v) :
    StableAt (ordinaryShift F u' v) u v := by
  intro A hA hv hu
  have hFA : F A := by
    rcases shift_origin hA with hh|hh
    · exact hh
    · exact (hh.2.1 hv).elim
  have hB := h A hFA hv hu
  have hnv : ¬ Has (exchange u v A) v := fun he => hu ((exchange_has_right hn A).mp he)
  by_cases hnu : Has (exchange u v A) u'
  · exact Or.inr (Or.inl ⟨hnu,hnv,Or.inl hB⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hnu,hnv,hB⟩))

theorem stableAt_persists_sequence {F : VS → Prop} {u v : V}
    (h : StableAt F u v) (hn : u ≠ v)
    (us : List V) (hus : v ∉ us) :
    StableAt (ordinaryShiftSequence F (us.map (·,v))) u v := by
  induction us generalizing F with
  | nil => exact h
  | cons x xs ih =>
    exact ih (stableAt_persists h hn)
      (fun hx => hus (List.mem_cons_of_mem _ hx))

theorem onePass_stable {F : VS → Prop} {v : V} (us : List V) (hv : v ∉ us) :
    ∀ u ∈ us, StableAt (ordinaryShiftSequence F (us.map (·,v))) u v := by
  induction us generalizing F with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≠ v := fun he => hv (by simp [he])
    have hxs : v ∉ xs := fun h => hv (List.mem_cons_of_mem _ h)
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact stableAt_persists_sequence (stableAt_after_own_shift hx) hx xs hxs
    · exact ih hxs u hu

theorem shift_onePass_tracked {v : V} {F : VS → Prop} {w : VS → ℕ}
    (us : List V) (hv : v ∉ us)
    (hW : ∀ u ∈ us, ∀ A, Has A v → ¬ Has A u → w A ≤ w (exchange u v A))
    (hF : IntersectingOn F (fun _ => True)) (hpos : ∀ A, F A → 0 < w A)
    {r : ℕ} (hRank : ∀ A, F A → card A ≤ r) :
    let G := ordinaryShiftSequence F (us.map (·,v))
    IntersectingOn G (fun _ => True) ∧ (∀ A, G A → 0 < w A) ∧
      (∀ A, G A → card A ≤ r) ∧ familyWeight w F ≤ familyWeight w G ∧
      (∀ u ∈ us, StableAt G u v) := by
  induction us generalizing F with
  | nil => exact ⟨hF,hpos,hRank,Nat.le_refl _,by simp⟩
  | cons u us ih =>
    have hn : u ≠ v := fun e => hv (by simp [e])
    let F' := ordinaryShift F u v
    have hRank' : ∀ A, F' A → card A ≤ r := by
      intro A ha
      obtain ⟨B,hB,rfl⟩ := (movedSet_image hn).mp ha
      rw [movedSet_card]
      exact hRank B hB
    obtain ⟨hI,hP,hR,hGrow,_⟩ := ih (F:=F')
      (fun h => hv (List.mem_cons_of_mem _ h))
      (fun x hx => hW x (List.mem_cons_of_mem _ hx))
      (shift_intersects_on hn trivial hF)
      (shift_positive_weight hpos (hW _ List.mem_cons_self)) hRank'
    exact ⟨hI,hP,hR,(shift_weight_nondecrease hn _ (hW _ List.mem_cons_self)).trans hGrow,
      onePass_stable (u::us) hv⟩

#print axioms onePass_stable
#print axioms shift_onePass_tracked

end General.Strict
