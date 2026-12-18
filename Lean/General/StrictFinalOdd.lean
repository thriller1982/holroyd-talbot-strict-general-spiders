module

/- SPDX-License-Identifier: MIT -/
public import General.StrictActualTransfer

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates Transfer

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell
noncomputable local instance : DecidableEq VS := Classical.decEq _

theorem familyCard_mono_strict {F G : VS → Prop} (h : ∀ A, F A → G A) :
    familyCard F ≤ familyCard G := by
  rw [← familyFinset_card,← familyFinset_card]
  exact Finset.card_le_card (fun A hA => mem_familyFinset.mpr (h A (mem_familyFinset.mp hA)))

theorem shiftSequence_append (xs ys : List (V × V)) (F : VS → Prop) :
    ordinaryShiftSequence F (xs ++ ys) = ordinaryShiftSequence (ordinaryShiftSequence F xs) ys := by
  induction xs generalizing F with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    exact ih (ordinaryShift F u v)

def TraceBranch.schedule (b : TraceBranch ell) : List (V × V) :=
  match b with
  | .even _ => spiderPairs ell
  | .odd j hj => spiderPairs ell ++ [(terminalSingle j hj,.centre)]

theorem TraceBranch.ambient_eq_schedule (b : TraceBranch ell) (r : ℕ) :
    b.ambient r = ordinaryShiftSequence (fun A => Independent A ∧ card A = r) b.schedule := by
  cases b with
  | even => rfl
  | odd =>
    simp only [TraceBranch.schedule,TraceBranch.ambient,shiftSequence_append]
    rfl

theorem TraceBranch.schedule_disjoint (b : TraceBranch ell) :
    b.schedule.Pairwise ShiftEndpointsDisjoint := by
  cases b with
  | even => exact spiderPairs_pairwise
  | odd j hj =>
    apply List.pairwise_append.mpr
    refine ⟨spiderPairs_pairwise,by simp,?_⟩
    intro p hp q hq
    have e : q = (terminalSingle j hj,.centre) := List.mem_singleton.mp hq
    subst q
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    have hu := terminalSingle_lone j hj a
    have hv := centre_lone a
    exact ⟨hu.1.symm,hv.1.symm,hu.2.symm,hv.2.symm⟩

theorem TraceBranch.schedule_target (b : TraceBranch ell) (p : V × V) (hp : p ∈ b.schedule) :
    p.1 ∈ selectedVertices ell := by
  cases b with
  | even =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact selected_pair_left a
  | odd j hj =>
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
      exact selected_pair_left a
    · rw [List.mem_singleton.mp hp]
      exact terminalSingle_selected j hj

theorem TraceBranch.schedule_source (b : TraceBranch ell) (p : V × V) (hp : p ∈ b.schedule) :
    p.2 ∉ selectedVertices ell := by
  cases b with
  | even =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact selected_pair_right_absent a
  | odd j hj =>
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
      exact selected_pair_right_absent a
    · rw [List.mem_singleton.mp hp]
      exact fun h => ((selectedVertices_iff _).mp h).2 rfl

theorem TraceBranch.schedule_ne (b : TraceBranch ell) (p : V × V) (hp : p ∈ b.schedule) :
    p.1 ≠ p.2 := fun he => b.schedule_source p hp (he ▸ b.schedule_target p hp)

theorem odd_shift_intersects_selected {F : VS → Prop} {r : ℕ}
    (hRank : ∀ A, F A → RankIndependent r A) (hI : Intersecting F)
    (j : Fin m) (hj : ell j % 2 = 1) :
    IntersectingOn (ordinaryShiftSequence F (TraceBranch.odd (ell:=ell) j hj).schedule)
      (fun x => x ∈ selectedVertices ell) := by
  let G := ordinaryShiftSequence F (spiderPairs ell)
  have hSub : ∀ A, G A → ordinaryShiftSequence (fun A => Independent A ∧ card A = r) (spiderPairs ell) A :=
    shiftSequence_subfamily _ hRank
  have hn : ∀ A, G A → Has A (terminalSingle j hj) → ¬ Has A .centre := by
    intro A hA hy hc
    exact ((actualShift_iff_admissible A).mp ((spiderShift_rank r A).mp (hSub A hA)).1).1 j hj hc hy
  have h0 := spider_pair_shift_intersects (fun A h => (hRank A h).1) hI
  have h1 := shift_intersects_drop_right (terminalSingle_ne_centre j hj)
    ((selectedVertices_iff _).mp (terminalSingle_selected j hj)).1 h0 hn
  change IntersectingOn (ordinaryShiftSequence F (spiderPairs ell ++ [(terminalSingle j hj,.centre)])) _
  rw [shiftSequence_append]
  intro A hA B hB
  obtain ⟨x,hx,ha,hb⟩ := h1 A hA B hB
  exact ⟨x,(selectedVertices_iff x).mpr hx,ha,hb⟩

def increasingTraceClosure (G : VS → Prop) (T : Finset V) : Prop :=
  ∃ A, G A ∧ selectTrace A ⊆ T

theorem increasingTraceClosure_intersecting {G : VS → Prop}
    (hG : IntersectingOn G (fun x => x ∈ selectedVertices ell)) :
    ∀ X ⊆ selectedFinset ell, ∀ Y ⊆ selectedFinset ell,
      increasingTraceClosure G X → increasingTraceClosure G Y → ¬ Disjoint X Y := by
  rintro X _ Y _ ⟨A,hA,hX⟩ ⟨B,hB,hY⟩ hD
  obtain ⟨x,hx,ha,hb⟩ := hG A hA B hB
  exact Finset.disjoint_left.mp hD (hX ((selectTrace_mem A x).mpr ⟨hx,ha⟩))
    (hY ((selectTrace_mem B x).mpr ⟨hx,hb⟩))

theorem main_bound_and_common_odd {r : ℕ} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InStrictRange ell r) (hr3 : 3 ≤ r) {i : Fin m} (hi : PreferredArm ell i)
    {F : VS → Prop} (hRank : ∀ A, F A → RankIndependent r A) (hI : Intersecting F)
    (j : Fin m) (hj : ell j % 2 = 1) :
    familyCard F ≤ (vertexStar r (leaf i (hl i))).items.length ∧
      (familyCard F = (vertexStar r (leaf i (hl i))).items.length →
        ∃ v, ∀ A, F A → Has A v) := by
  classical
  let b := TraceBranch.odd (ell:=ell) j hj
  let G := ordinaryShiftSequence F b.schedule
  let E := increasingTraceClosure G
  let best := (vertexStar r (leaf i (hl i))).items.length
  have hSub : ∀ A, G A → b.ambient r A := by
    rw [b.ambient_eq_schedule]
    exact shiftSequence_subfamily _ hRank
  have hCount : familyCard G = familyCard F :=
    shiftSequence_preserves_size b.schedule b.schedule_ne
  have hL : familyCard F ≤ ambientEventCount b r E := by
    rw [← hCount]
    exact familyCard_mono_strict (fun A h => ⟨hSub A h,⟨A,h,Finset.Subset.rfl⟩⟩)
  have hMeets : IntersectingOn G (fun x => x ∈ selectedVertices ell) :=
    odd_shift_intersects_selected hRank hI j hj
  have hInc : ∀ ⦃X Y : Finset V⦄, X ⊆ Y → Y ⊆ selectedFinset ell → E X → E Y := by
    rintro X Y hXY _ ⟨A,hA,hX⟩
    exact ⟨A,hA,hX.trans hXY⟩
  obtain ⟨hB,hEq⟩ := actual_strict_transfer b r hr3 hm hl hr E
    hInc (increasingTraceClosure_intersecting hMeets)
  have hUp : bestMarginalCount b r ≤ best := by
    apply bestMarginalCount_upper b r best (by omega) hl
    intro k
    change familyCard (starPredicate r (leaf k (hl k))) ≤ best
    rw [vertexStar_card]
    exact (graph_leaf_star_attains hm hl hr.toInRange hi).2.2 _
  refine ⟨hL.trans (hB.trans hUp),?_⟩
  intro hf
  have heq : ambientEventCount b r E = bestMarginalCount b r := by omega
  obtain ⟨x,hx,hCommon⟩ := hEq heq
  have hFinal (A : VS) (hA : G A) : Has A x :=
    (selectTrace_mem A x |>.mp (hCommon (selectTrace A) (selectTrace_sub A)
      ((selectedTrace_card_le A).trans_eq (b.ambient_rank r (hSub A hA)))
      ⟨A,hA,Finset.Subset.rfl⟩)).2
  have hFinalCard : familyCard (AmbientStar (b.ambient r) x) ≤ familyCard F :=
    (bestMarginalCount_bounds b r x hx).trans (hUp.trans_eq hf.symm)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  subst r
  have hSize := selected_vertices_capacity hm hl hr
  have hSize' : 2*k+2 ≤ (selectedVertices ell).length := by omega
  rw [b.ambient_eq_schedule] at hFinalCard
  obtain ⟨v,_,hv⟩ := reverse_saturated_schedule b.schedule selectedVertices_nodup hSize'
    b.schedule_disjoint b.schedule_ne b.schedule_target b.schedule_source hRank
    (fun A hA => (hRank A hA).2) hI (fun A hA hSel => ⟨selected_subsets_independent hSel,hA⟩)
    x hx hFinal hFinalCard
  exact ⟨v,hv⟩

#print axioms main_bound_and_common_odd

end General.Strict
