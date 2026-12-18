module

/- SPDX-License-Identifier: MIT -/
public import General.StrictForwardShift
public import General.StrictReverseSequence
public import General.StrictBridge
public import General.StrictPathRates
public import General.Rank

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

abbrev PairIndex (ell : Fin m → ℕ) := Σ i, Fin (ell i/2)

def pairLeft (p : PairIndex ell) : V :=
  .arm p.1 ⟨ell p.1-1-2*p.2.val, by have := p.2.isLt; omega⟩

def pairRight (p : PairIndex ell) : V :=
  .arm p.1 ⟨ell p.1-2-2*p.2.val, by have := p.2.isLt; omega⟩

def pairCoordinates (p : PairIndex ell) : V × V := (pairLeft p,pairRight p)

theorem pair_edge (p : PairIndex ell) : Edge (pairLeft p) (pairRight p) := by
  change p.1 = p.1 ∧
    (ell p.1-1-2*p.2.val+1=ell p.1-2-2*p.2.val ∨ ell p.1-2-2*p.2.val+1=ell p.1-1-2*p.2.val)
  have := p.2.isLt
  exact ⟨rfl,Or.inr (by omega)⟩

theorem pair_ne (p : PairIndex ell) : pairLeft p ≠ pairRight p := by
  intro he
  exact edge_irrefl _ (he ▸ pair_edge p)

private def pairArmTag : V → Option (Fin m)
  | .centre => none
  | .arm i _ => some i

private def pairDepth : V → ℕ
  | .centre => 0
  | .arm _ j => j.val

theorem cross_pair_left_right (p q : PairIndex ell) : pairLeft p ≠ pairRight q := by
  intro h
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  unfold pairLeft pairRight at h
  have hi : i = j := Option.some.inj (congrArg pairArmTag h)
  subst j
  have he : ell i-1-2*a.val = ell i-2-2*b.val := congrArg pairDepth h
  have ha := a.isLt
  have hb := b.isLt
  omega

theorem pairLeft_injective : Function.Injective (pairLeft (ell:=ell)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  unfold pairLeft at h
  have hi : i = j := Option.some.inj (congrArg pairArmTag h)
  subst j
  have he : ell i-1-2*a.val = ell i-1-2*b.val := congrArg pairDepth h
  have ha := a.isLt
  have hb := b.isLt
  have hab : a = b := Fin.ext (by omega)
  subst b
  rfl

theorem pairRight_injective : Function.Injective (pairRight (ell:=ell)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  unfold pairRight at h
  have hi : i = j := Option.some.inj (congrArg pairArmTag h)
  subst j
  have he : ell i-2-2*a.val = ell i-2-2*b.val := congrArg pairDepth h
  have ha := a.isLt
  have hb := b.isLt
  have hab : a = b := Fin.ext (by omega)
  subst b
  rfl

theorem disjoint_pairCoordinates {p q : PairIndex ell} (h : p ≠ q) :
    ShiftEndpointsDisjoint (pairCoordinates p) (pairCoordinates q) :=
  ⟨fun he => h (pairLeft_injective he),cross_pair_left_right p q,
    (cross_pair_left_right q p).symm, fun he => h (pairRight_injective he)⟩

def armPairIndices (ell : Fin m → ℕ) (i : Fin m) : List (PairIndex ell) :=
  (indices (ell i/2)).map (fun a => ⟨i,a⟩)

def spiderPairIndices (ell : Fin m → ℕ) : List (PairIndex ell) :=
  (indices m).flatMap (armPairIndices ell)

def spiderPairs (ell : Fin m → ℕ) : List (Vertex ell × Vertex ell) :=
  (spiderPairIndices ell).map pairCoordinates

private theorem armPairIndices_nodup (i : Fin m) : (armPairIndices ell i).Nodup := by
  unfold armPairIndices
  apply nodup_map_on _ (nodup_indices _)
  intro a _ b _ he
  cases he
  rfl

private theorem pairIndices_nodup_aux {xs : List (Fin m)} (hx : xs.Nodup) :
    (xs.flatMap (armPairIndices ell)).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hx
    apply List.pairwise_append.mpr
    refine ⟨armPairIndices_nodup i,ih hs,?_⟩
    intro p hp q hq he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hq
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    have hh : i = j := congrArg Sigma.fst he
    exact hi (hh.symm ▸ hj)

theorem spiderPairs_pairwise : (spiderPairs ell).Pairwise ShiftEndpointsDisjoint := by
  unfold spiderPairs
  rw [List.pairwise_map]
  exact (pairIndices_nodup_aux (ell:=ell) (nodup_indices m)).imp
    (fun h => disjoint_pairCoordinates h)

/-- The coordinates retained after the pair shifts, including the hub. -/
def leftOrCentre (v : V) : Prop :=
  match v with
  | .centre => True
  | .arm i k => (ell i-1-k.val)%2 = 0

theorem pairLeft_retained (p : PairIndex ell) : leftOrCentre (pairLeft p) := by
  change (ell p.1-1-(ell p.1-1-2*p.2.val))%2 = 0
  have := p.2.isLt
  omega

theorem pairRight_not_retained (p : PairIndex ell) : ¬ leftOrCentre (pairRight p) := by
  change ¬ (ell p.1-1-(ell p.1-2-2*p.2.val))%2 = 0
  have := p.2.isLt
  omega

theorem missing_retained_is_right {v : V} (h : ¬ leftOrCentre v) : ∃ p, v = pairRight p := by
  cases v with
  | centre => exact False.elim (h trivial)
  | arm i k =>
    change ¬ (ell i-1-k.val)%2 = 0 at h
    let x := ell i-1-k.val
    have hx : x % 2 = 1 := by dsimp [x]; omega
    have he : x < ell i := by dsimp [x]; have := k.isLt; omega
    let p : PairIndex ell := ⟨i,⟨x/2,by omega⟩⟩
    refine ⟨p,?_⟩
    unfold pairRight
    apply congrArg (Vertex.arm i)
    apply Fin.ext
    dsimp [p,x]
    dsimp [x] at hx
    have := k.isLt
    omega

theorem pair_mem_indices (p : PairIndex ell) : p ∈ spiderPairIndices ell := by
  obtain ⟨i,k⟩ := p
  exact List.mem_flatMap.mpr ⟨i,mem_indices _,List.mem_map.mpr ⟨k,mem_indices _,rfl⟩⟩

theorem no_right_iff_retained (x : V) :
    x ∉ (spiderPairs ell).map Prod.snd ↔ leftOrCentre x := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨p,hp⟩ := missing_retained_is_right hx
    exact h (List.mem_map.mpr ⟨pairCoordinates p,List.mem_map.mpr ⟨p,pair_mem_indices p,rfl⟩,hp.symm⟩)
  · intro hx h
    obtain ⟨p,hp,he⟩ := List.mem_map.mp h
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    change pairRight q = x at he
    exact pairRight_not_retained q (he.symm ▸ hx)

/-- After the actual leaf-to-hub pair schedule, the intersections are on
    the hub or on a left/single position, as claimed in Section 4. -/
theorem spider_pair_shift_intersects {F : VS → Prop} (hI : ∀ A, F A → Independent A)
    (hF : Intersecting F) : IntersectingOn (ordinaryShiftSequence F (spiderPairs ell)) leftOrCentre := by
  have hN : ∀ p ∈ spiderPairs ell, p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact pair_ne q
  have hD : ∀ p ∈ spiderPairs ell, ∀ A, F A → Has A p.1 → ¬ Has A p.2 := by
    intro p hp A hA h1 h2
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact hI A hA h1 h2 (pair_edge q)
  have hAll : IntersectingOn F (fun _ => True) := by
    intro A hA B hB
    obtain ⟨x,hAx,hBx⟩ := hF hA hB
    exact ⟨x,trivial,hAx,hBx⟩
  have hh := shiftSequence_intersects_retained (spiderPairs ell) spiderPairs_pairwise hN
    (fun _ _ => trivial) hD hAll
  intro A hA B hB
  obtain ⟨x,hx,hAx,hBx⟩ := hh A hA B hB
  exact ⟨x,(no_right_iff_retained x).mp hx.2,hAx,hBx⟩

theorem strict_rank_leg_budget {r : ℕ} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InStrictRange ell r) :
    2*r ≤ total (indices m) (fun i => PathRates.beta (ell i)) := by
  rw [inStrictRange_iff (minimumRank_exact hm hl)] at hr
  have hh : 2*r < centreRank ell := hr.2.trans_le (Nat.min_le_left _ _)
  have he (i : Fin m) : PathFacts.ceilThird (ell i-1) = PathRates.beta (ell i) := by
    have := hl i
    unfold PathFacts.ceilThird PathRates.beta
    omega
  unfold centreRank at hh
  simp_rw [he] at hh
  omega

#print axioms spider_pair_shift_intersects
#print axioms strict_rank_leg_budget


def selectedWidth (l : ℕ) : ℕ := (l+1)/2

def selectedAt (i : Fin m) (a : Fin (selectedWidth (ell i))) : V :=
  .arm i ⟨ell i-1-2*a.val,by have := a.isLt; unfold selectedWidth at *; omega⟩

def selectedArm (ell : Fin m → ℕ) (i : Fin m) : List (Vertex ell) :=
  (indices (selectedWidth (ell i))).map (selectedAt i)

def selectedVertices (ell : Fin m → ℕ) : List (Vertex ell) :=
  (indices m).flatMap (selectedArm ell)

private theorem selectedArm_nodup (i : Fin m) : (selectedArm ell i).Nodup := by
  unfold selectedArm
  apply nodup_map_on _ (nodup_indices _)
  intro a _ b _ he
  apply Fin.ext
  have hh : ell i-1-2*a.val = ell i-1-2*b.val := congrArg pairDepth he
  have ha := a.isLt
  have hb := b.isLt
  unfold selectedWidth at ha hb
  omega

private theorem selectedVertices_aux {xs : List (Fin m)} (hx : xs.Nodup) :
    (xs.flatMap (selectedArm ell)).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hx
    apply List.pairwise_append.mpr
    refine ⟨selectedArm_nodup i,ih hs,?_⟩
    intro p hp q hq he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hq
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    have hh : i=j := Option.some.inj (congrArg pairArmTag he)
    exact hi (hh.symm ▸ hj)

theorem selectedVertices_nodup : (selectedVertices ell).Nodup :=
  selectedVertices_aux (nodup_indices _)

theorem selectedVertices_length :
    (selectedVertices ell).length = total (indices m) (fun i => selectedWidth (ell i)) := by
  unfold selectedVertices
  generalize indices m = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.flatMap_cons,List.length_append,total,ih,selectedArm,List.length_map,length_indices,List.map_cons,List.sum_cons]

theorem selectedAt_retained (i : Fin m) (a : Fin (selectedWidth (ell i))) :
    leftOrCentre (selectedAt i a) := by
  change (ell i-1-(ell i-1-2*a.val))%2 = 0
  have ha := a.isLt
  unfold selectedWidth at ha
  omega

theorem selectedVertices_iff (x : V) :
    x ∈ selectedVertices ell ↔ leftOrCentre x ∧ x ≠ .centre := by
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact ⟨selectedAt_retained i a,fun h => by cases h⟩
  · rintro ⟨h,hn⟩
    cases x with
    | centre => exact (hn rfl).elim
    | arm i x =>
      change (ell i-1-x.val)%2=0 at h
      let a : Fin (selectedWidth (ell i)) := ⟨(ell i-1-x.val)/2,by
        have := x.isLt; unfold selectedWidth; omega⟩
      apply List.mem_flatMap.mpr
      refine ⟨i,mem_indices i,List.mem_map.mpr ⟨a,mem_indices _,?_⟩⟩
      unfold selectedAt
      apply congrArg (Vertex.arm i)
      apply Fin.ext
      dsimp [a]
      have := x.isLt
      omega

theorem selected_pair_left (p : PairIndex ell) : pairLeft p ∈ selectedVertices ell :=
  (selectedVertices_iff _).mpr ⟨pairLeft_retained p,fun h => by cases p; cases h⟩

theorem selected_pair_right_absent (p : PairIndex ell) : pairRight p ∉ selectedVertices ell :=
  fun h => pairRight_not_retained p ((selectedVertices_iff _).mp h).1

theorem selected_vertices_no_edge {x y : V} (hx : x ∈ selectedVertices ell)
    (hy : y ∈ selectedVertices ell) : ¬ Edge x y := by
  obtain ⟨hxP,hxC⟩ := (selectedVertices_iff x).mp hx
  obtain ⟨hyP,hyC⟩ := (selectedVertices_iff y).mp hy
  cases x with
  | centre => exact (hxC rfl).elim
  | arm i a =>
    cases y with
    | centre => exact (hyC rfl).elim
    | arm j b =>
      intro he
      obtain ⟨hi,he⟩ := he
      subst j
      change (ell i-1-a.val)%2 = 0 at hxP
      change (ell i-1-b.val)%2 = 0 at hyP
      have ha := a.isLt
      have hb := b.isLt
      omega

theorem selected_subsets_independent {A : VS} (h : ∀ x, Has A x → x∈selectedVertices ell) :
    Independent A :=
  fun {_ _} hx hy => selected_vertices_no_edge (h _ hx) (h _ hy)

theorem selected_vertices_capacity {r : ℕ} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InStrictRange ell r) : 2*r ≤ (selectedVertices ell).length := by
  rw [selectedVertices_length]
  have hb := strict_rank_leg_budget hm hl hr
  apply Nat.le_trans hb
  apply total_mono
  intro i _
  unfold PathRates.beta selectedWidth
  omega

theorem pure_selected_retained {A : VS} {r : ℕ} (hr : card A = r)
    (hSel : ∀ x, Has A x → x∈selectedVertices ell) :
    ordinaryShiftSequence (RankIndependent r) (spiderPairs ell) A := by
  apply shiftSequence_has_pure ⟨selected_subsets_independent hSel,hr⟩
  intro p hp h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact selected_pair_right_absent q (hSel _ h)

#print axioms selected_vertices_no_edge
#print axioms selected_vertices_capacity
#print axioms pure_selected_retained

end General.Strict
