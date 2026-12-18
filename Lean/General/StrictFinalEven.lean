module

/- SPDX-License-Identifier: MIT -/
public import General.StrictEvenProjection
public import General.StrictWeightedOnePass
public import General.StrictWeightedReverse

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates Transfer

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell
noncomputable local instance : DecidableEq VS := Classical.decEq _

theorem scopedEvenWeight_support {r : ℕ} {A : VS} (h : 0 < scopedEvenWeight r A) : ScopeEven A := by
  classical
  by_contra hn
  rw [scopedEvenWeight,ite_eq_right hn] at h
  omega

theorem evenProjected_intersecting {G : VS → Prop} (hG : IntersectingOn G leftOrCentre) :
    Intersecting (fun S => ∃ A, G A ∧ evenProject A = S) := by
  rintro S T ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
  obtain ⟨x,hx,ha,hb⟩ := hG A hA B hB
  exact ⟨x,(evenProject_has A x).mpr ⟨ha,hx⟩,(evenProject_has B x).mpr ⟨hb,hx⟩⟩

theorem even_pure_weight_positive (hE : ∀ i, ell i % 2 = 0) {i : V} {k : ℕ}
    (hi : i ∈ selectedVertices ell) (S : List V) (hS : PureTail ((selectedVertices ell).erase i) k S) :
    0 < scopedEvenWeight (k+1) (adjoin i S) := by
  have hn : i ∉ S := fun h => selectedVertices_nodup.not_mem_erase (hS.2.2 i h)
  have hc : card (adjoin i S) = k+1 := (card_adjoin hS.1 hn).trans (congrArg (·+1) hS.2.1)
  have hSel (x : V) (hx : Has (adjoin i S) x) : x ∈ selectedVertices ell :=
    ((adjoin_has i S x).mp hx).elim (fun h => h.symm ▸ hi)
      (fun hh => List.mem_of_mem_erase (hS.2.2 x hh))
  have hAmb := (TraceBranch.even hE).pure_retained (k+1) hc hSel
  have hP := scopedEvenWeight_positive hE (k+1) hAmb
  rwa [evenProject_eq_self (fun x hx => ((selectedVertices_iff x).mp (hSel x hx)).1)] at hP

theorem common_of_shiftSequence_not_target (xs : List (V × V)) {F : VS → Prop} {x : V}
    (hn : ∀ p ∈ xs, p.1 ≠ p.2) (hx : ∀ p ∈ xs, x ≠ p.1)
    (h : ∀ A, ordinaryShiftSequence F xs A → Has A x) : ∀ A, F A → Has A x := by
  induction xs generalizing F with
  | nil => exact h
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    have hh := ih (fun q hq => hn q (List.mem_cons_of_mem _ hq))
      (fun q hq => hx q (List.mem_cons_of_mem _ hq)) h
    exact common_of_shift_not_target (hn _ List.mem_cons_self) (hx _ List.mem_cons_self) hh

theorem main_bound_and_common_even {r : ℕ} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InStrictRange ell r) (hr3 : 3 ≤ r) {i : Fin m} (hi : PreferredArm ell i)
    {F : VS → Prop} (hRank : ∀ A, F A → RankIndependent r A) (hI : Intersecting F)
    (hE : ∀ j, ell j % 2 = 0) :
    familyCard F ≤ (vertexStar r (leaf i (hl i))).items.length ∧
      (familyCard F = (vertexStar r (leaf i (hl i))).items.length →
        ∃ v, ∀ A, F A → Has A v) := by
  classical
  let b := TraceBranch.even hE
  let G := ordinaryShiftSequence F b.schedule
  let H : VS → Prop := fun S => ∃ A, G A ∧ evenProject A = S
  let w := scopedEvenWeight (ell:=ell) r
  let B := selectedVertices ell
  let best := (vertexStar r (leaf i (hl i))).items.length
  have hB : B.Nodup := selectedVertices_nodup
  have hSize : 2*r ≤ B.length := selected_vertices_capacity hm hl hr
  have hc : (Vertex.centre : V) ∉ B := fun h => ((selectedVertices_iff _).mp h).2 rfl
  have hSub : ∀ A, G A → b.ambient r A := by
    rw [b.ambient_eq_schedule]
    exact shiftSequence_subfamily _ hRank
  have hCount : familyCard G = familyCard F :=
    shiftSequence_preserves_size b.schedule b.schedule_ne
  have hW (u : V) (hu : u ∈ B) (S : VS) (hs : Has S .centre) (hn : ¬ Has S u) :
      w S ≤ w (exchange u .centre S) := scopedEvenWeight_exchange_selected hE r hu S hs hn
  have hHi : Intersecting H :=
    evenProjected_intersecting (spider_pair_shift_intersects (fun A h => (hRank A h).1) hI)
  have hHp : ∀ A, H A → 0 < w A := by
    rintro A ⟨X,hX,rfl⟩
    exact scopedEvenWeight_positive hE r (hSub X hX)
  have hHr : ∀ A, H A → card A ≤ r := by
    rintro A ⟨X,hX,rfl⟩
    exact (evenProject_card_le X).trans_eq (b.ambient_rank r (hSub X hX))
  let J := ordinaryShiftSequence H (B.map (·,.centre))
  have hInt : IntersectingOn H (fun _ => True) := by
    intro A hA C hC
    obtain ⟨x,ha,hc⟩ := hHi hA hC
    exact ⟨x,trivial,ha,hc⟩
  obtain ⟨hJI,hJP,hJR,hGrow,hSt⟩ := shift_onePass_tracked B hc hW hInt hHp hHr
  change familyWeight w H ≤ familyWeight w J at hGrow
  have hJI' : Intersecting J := by
    intro A C hA hC
    obtain ⟨x,_,ha,hc⟩ := hJI A hA C hC
    exact ⟨x,ha,hc⟩
  have hScope : ∀ A, J A → ∀ x, Has A x → x ∈ B ∨ x = .centre := by
    intro A hA x hx
    by_cases h : x = .centre
    · exact Or.inr h
    · exact Or.inl ((selectedVertices_iff x).mpr ⟨scopedEvenWeight_support (hJP A hA) x hx,h⟩)
  have hJMeet : IntersectingOn J (fun x => x ∈ B) :=
    stable_trace_intersects_selected hB hSize hc hJI' hSt hJR hScope
  let E := increasingTraceClosure J
  have hL : familyCard F ≤ familyWeight w H := by
    rw [← hCount,scopedEvenWeight_family_eq_count hE]
    exact familyCard_mono_strict (fun A hA => ⟨hSub A hA,A,hA,rfl⟩)
  have hM : familyWeight w J ≤ ambientEventCount b r E := by
    rw [scopedEvenWeight_family_eq_count hE]
    apply familyCard_mono_strict
    rintro A ⟨hA,hJ⟩
    refine ⟨hA,evenProject A,hJ,?_⟩
    rw [evenProject_trace]
  have hInc : ∀ ⦃X Y : Finset V⦄, X ⊆ Y → Y ⊆ selectedFinset ell → E X → E Y := by
    rintro X Y hXY _ ⟨A,hA,hX⟩
    exact ⟨A,hA,hX.trans hXY⟩
  obtain ⟨hUp,hEq⟩ := actual_strict_transfer b r hr3 hm hl hr E hInc
    (increasingTraceClosure_intersecting hJMeet)
  have hCeil : bestMarginalCount b r ≤ best := by
    apply bestMarginalCount_upper b r best (by omega) hl
    intro k
    change familyCard (starPredicate r (leaf k (hl k))) ≤ best
    rw [vertexStar_card]
    exact (graph_leaf_star_attains hm hl hr.toInRange hi).2.2 _
  refine ⟨hL.trans (hGrow.trans (hM.trans (hUp.trans hCeil))),?_⟩
  intro hf
  have hFull : ambientEventCount b r E = bestMarginalCount b r := by omega
  have hWEq : familyWeight w J = familyWeight w H := by omega
  have hWCap : bestMarginalCount b r ≤ familyWeight w H := by omega
  obtain ⟨x,hx,hAll⟩ := hEq hFull
  have hCommon (A : VS) (hA : J A) : Has A x :=
    (selectTrace_mem A x |>.mp (hAll (selectTrace A) (selectTrace_sub A)
      ((selectedTrace_card_le A).trans (hJR A hA)) ⟨A,hA,Finset.Subset.rfl⟩)).2
  have hxLc := ((selectedVertices_iff x).mp hx).1
  have hCap : familyWeight w (fun A => Has A x) ≤ familyWeight w H :=
    (scopedEvenWeight_star hE r hxLc).le.trans ((bestMarginalCount_bounds b r x hx).trans hWCap)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  subst r
  have hSize' : 2*k+2 ≤ B.length := by omega
  have hRev := reverse_weighted_trace_sequence B hB hSize' hc hx (fun _ hh => hh)
    hW hHr hHi (fun S hS => even_pure_weight_positive hE hx S hS) hCommon hWEq hCap
  rcases hRev with hX|hHub
  · have hFinal (A : VS) (hA : G A) : Has A x :=
      ((evenProject_has A x).mp (hX _ ⟨A,hA,rfl⟩)).1
    have hFinalCard : familyCard (AmbientStar (b.ambient (k+1)) x) ≤ familyCard F :=
      (bestMarginalCount_bounds b _ x hx).trans (hCeil.trans_eq hf.symm)
    rw [b.ambient_eq_schedule] at hFinalCard
    obtain ⟨v,_,hv⟩ := reverse_saturated_schedule b.schedule hB hSize'
      b.schedule_disjoint b.schedule_ne b.schedule_target b.schedule_source hRank
      (fun A hA => (hRank A hA).2) hI (fun A hA hSel => ⟨selected_subsets_independent hSel,hA⟩)
      x hx hFinal hFinalCard
    exact ⟨v,hv⟩
  · have hFinal (A : VS) (hA : G A) : Has A .centre :=
      ((evenProject_has A .centre).mp (hHub _ ⟨A,hA,rfl⟩)).1
    refine ⟨.centre,?_⟩
    have hN (p : V × V) (hp : p ∈ b.schedule) : Vertex.centre ≠ p.1 ∧ Vertex.centre ≠ p.2 := by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
      exact centre_lone a
    exact common_of_shiftSequence_not_target b.schedule b.schedule_ne (fun p hp => (hN p hp).1) hFinal

#print axioms main_bound_and_common_even

end General.Strict
