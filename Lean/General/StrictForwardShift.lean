module

/- SPDX-License-Identifier: MIT -/
public import General.StrictReverseShift
public import General.ArmMoves
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : Nat} {ell : Fin m → Nat}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

def IntersectingOn (F : VS → Prop) (P : V → Prop) : Prop :=
  ∀ A, F A → ∀ B, F B → ∃ x, P x ∧ Has A x ∧ Has B x

theorem ordinaryShift_mono {F G : VS → Prop} (h : ∀ A, F A → G A) (u v : V) :
    ∀ A, ordinaryShift F u v A → ordinaryShift G u v A := by
  intro A hA
  unfold ordinaryShift at *
  grind

theorem shift_origin {F : VS → Prop} {u v : V} {A : VS} (hA : ordinaryShift F u v A) :
    F A ∨ (Has A u ∧ ¬ Has A v ∧ F (exchange u v A)) := by
  unfold ordinaryShift at hA
  grind

theorem shift_origin_right {F : VS → Prop} {u v : V} {A : VS}
    (hA : ordinaryShift F u v A) (hu : ¬ Has A u) (hv : Has A v) :
    F A ∧ F (exchange u v A) := by
  unfold ordinaryShift at hA
  grind

theorem shift_no_double {F : VS → Prop} {u v : V}
    (hn : ∀ A, F A → Has A u → ¬ Has A v)
    {A : VS} (hA : ordinaryShift F u v A) (hu : Has A u) : ¬ Has A v := by
  rcases shift_origin hA with h | h
  · exact hn A h hu
  · exact h.2.1

private theorem shift_pair_new_left {F : VS → Prop} {P : V → Prop} {u v : V}
    (huv : u ≠ v) (hPu : P u) (hf : IntersectingOn F P) {A B : VS}
    (huA : Has A u) (hvA : ¬ Has A v) (hAn : F (exchange u v A))
    (hB : ordinaryShift F u v B) :
    ∃ x, P x ∧ x ≠ v ∧ Has A x ∧ Has B x := by
  classical
  by_cases huB : Has B u
  · exact ⟨u,hPu,huv,huA,huB⟩
  by_cases hvB : Has B v
  · have h := (shift_origin_right hB huB hvB).2
    obtain ⟨x,hPx,hxA,hxB⟩ := hf _ hAn _ h
    have hxu : x ≠ u := fun he => hvA ((exchange_has_left A).mp (he ▸ hxA))
    have hxv : x ≠ v := fun he => huB ((exchange_has_right huv B).mp (he ▸ hxB))
    exact ⟨x,hPx,hxv,(exchange_has_of_ne hxu hxv A).mp hxA,
      (exchange_has_of_ne hxu hxv B).mp hxB⟩
  · have h : F B := (shift_origin hB).resolve_right (fun h => huB h.1)
    obtain ⟨x,hPx,hxA,hxB⟩ := hf _ hAn _ h
    have hxu : x ≠ u := fun he => huB (he ▸ hxB)
    have hxv : x ≠ v := fun he => hvB (he ▸ hxB)
    exact ⟨x,hPx,hxv,(exchange_has_of_ne hxu hxv A).mp hxA,hxB⟩

/-- Ordinary shifts preserve intersection on the tracked coordinates. -/
theorem shift_intersects_on {F : VS → Prop} {P : V → Prop} {u v : V}
    (huv : u ≠ v) (hPu : P u) (hf : IntersectingOn F P) :
    IntersectingOn (ordinaryShift F u v) P := by
  intro A hA B hB
  rcases shift_origin hA with ha | ha
  · rcases shift_origin hB with hb | hb
    · exact hf _ ha _ hb
    · obtain ⟨x,hx,_,hxB,hxA⟩ := shift_pair_new_left huv hPu hf hb.1 hb.2.1 hb.2.2 hA
      exact ⟨x,hx,hxA,hxB⟩
  · obtain ⟨x,hx,_,hxA,hxB⟩ := shift_pair_new_left huv hPu hf ha.1 ha.2.1 ha.2.2 hB
    exact ⟨x,hx,hxA,hxB⟩

/-- When no old set could contain both endpoints, the right coordinate can
    be removed from the tracked intersections immediately after shifting. -/
theorem shift_intersects_drop_right {F : VS → Prop} {P : V → Prop} {u v : V}
    (huv : u ≠ v) (hPu : P u) (hf : IntersectingOn F P)
    (hn : ∀ A, F A → Has A u → ¬ Has A v) :
    IntersectingOn (ordinaryShift F u v) (fun x => P x ∧ x ≠ v) := by
  classical
  intro A hA B hB
  rcases shift_origin hA with ha | ha
  · rcases shift_origin hB with hb | hb
    · by_cases hvA : Has A v <;> by_cases hvB : Has B v
      · have hnuA : ¬ Has A u := fun hu => hn A ha hu hvA
        have hnuB : ¬ Has B u := fun hu => hn B hb hu hvB
        have hA' := (shift_origin_right hA hnuA hvA).2
        obtain ⟨x,hPx,hxA,hxB⟩ := hf _ hA' _ hb
        have hxu : x ≠ u := fun he => hnuB (he ▸ hxB)
        have hxv : x ≠ v := fun he => hnuA ((exchange_has_right huv A).mp (he ▸ hxA))
        exact ⟨x,⟨hPx,hxv⟩,(exchange_has_of_ne hxu hxv A).mp hxA,hxB⟩
      · obtain ⟨x,hPx,hxA,hxB⟩ := hf _ ha _ hb
        exact ⟨x,⟨hPx,fun he => hvB (he ▸ hxB)⟩,hxA,hxB⟩
      · obtain ⟨x,hPx,hxA,hxB⟩ := hf _ ha _ hb
        exact ⟨x,⟨hPx,fun he => hvA (he ▸ hxA)⟩,hxA,hxB⟩
      · obtain ⟨x,hPx,hxA,hxB⟩ := hf _ ha _ hb
        exact ⟨x,⟨hPx,fun he => hvA (he ▸ hxA)⟩,hxA,hxB⟩
    · obtain ⟨x,hPx,hxv,hxB,hxA⟩ := shift_pair_new_left huv hPu hf hb.1 hb.2.1 hb.2.2 hA
      exact ⟨x,⟨hPx,hxv⟩,hxA,hxB⟩
  · obtain ⟨x,hPx,hxv,hxA,hxB⟩ := shift_pair_new_left huv hPu hf ha.1 ha.2.1 ha.2.2 hB
    exact ⟨x,⟨hPx,hxv⟩,hxA,hxB⟩

#print axioms shift_intersects_on
#print axioms shift_intersects_drop_right


theorem exchange_card (u v : V) (A : VS) : card (exchange u v A) = card A := by
  classical
  let s := Equiv.swap u v
  let e : Bijection V := ⟨s,s.symm,s.left_inv,s.right_inv⟩
  have he : exchange u v A = ArmMoves.push e A := by
    apply vertexSet_ext
    intro x
    unfold exchange
    rw [ofPredicate_has]
    change (if x = u then Has A v else if x = v then Has A u else Has A x) ↔ Has A (s.symm x)
    rw [show s.symm = s from Equiv.symm_swap u v]
    unfold s
    rw [Equiv.swap_apply_def]
    split <;> (try split) <;> simp_all
  rw [he,ArmMoves.push_card]

noncomputable def movedSet (F : VS → Prop) (u v : V) (A : VS) : VS := by
  classical
  exact if ¬ Has A u ∧ Has A v ∧ ¬ F (exchange u v A) then exchange u v A else A

theorem movedSet_card (F : VS → Prop) (u v : V) (A : VS) :
    card (movedSet F u v A) = card A := by
  classical
  unfold movedSet
  split
  · exact exchange_card u v A
  · rfl

theorem movedSet_mem {F : VS → Prop} {u v : V} (huv : u ≠ v) {A : VS} (hA : F A) :
    ordinaryShift F u v (movedSet F u v A) := by
  classical
  unfold movedSet
  split
  · rename_i h
    refine Or.inr (Or.inl ⟨(exchange_has_left A).mpr h.2.1,?_,Or.inr ?_⟩)
    · exact fun he => h.1 ((exchange_has_right huv A).mp he)
    · simpa only [exchange_exchange huv] using hA
  · rename_i h
    by_cases h1 : Has A u <;> by_cases h2 : Has A v <;>
      simp_all [ordinaryShift]

theorem movedSet_image {F : VS → Prop} {u v : V} (huv : u ≠ v) {B : VS} :
    ordinaryShift F u v B ↔ ∃ A, F A ∧ movedSet F u v A = B := by
  classical
  constructor
  · intro hB
    by_cases h : F B
    · refine ⟨B,h,?_⟩
      unfold movedSet
      split
      · rename_i hf
        exact False.elim (hf.2.2 (shift_origin_right hB hf.1 hf.2.1).2)
      · rfl
    · obtain ⟨hu,hv,he⟩ := (shift_origin hB).resolve_left h
      refine ⟨exchange u v B,he,?_⟩
      have hn : ¬ Has (exchange u v B) u := fun hx => hv ((exchange_has_left B).mp hx)
      have hy : Has (exchange u v B) v := (exchange_has_right huv B).mpr hu
      unfold movedSet
      rw [ite_eq_left ⟨hn,hy,by simpa only [exchange_exchange huv] using h⟩,exchange_exchange huv]
  · rintro ⟨A,hA,rfl⟩
    exact movedSet_mem huv hA

theorem movedSet_inj_on {F : VS → Prop} {u v : V} (huv : u ≠ v)
    {A B : VS} (hA : F A) (hB : F B) (he : movedSet F u v A = movedSet F u v B) :
    A = B := by
  classical
  unfold movedSet at he
  split at he <;> split at he
  · exact exchange_exchange huv A ▸ exchange_exchange huv B ▸ congrArg (exchange u v) he
  · rename_i h _
    exact False.elim (h.2.2 (he.symm ▸ hB))
  · rename_i _ h
    exact False.elim (h.2.2 (he ▸ hA))
  · exact he

theorem ordinaryShift_preserves_size {F : VS → Prop} {u v : V} (huv : u ≠ v) :
    familyCard (ordinaryShift F u v) = familyCard F := by
  classical
  let L := select (vertexSets ell).items F
  let R := select (vertexSets ell).items (ordinaryShift F u v)
  have hL : L.Nodup := nodup_select (vertexSets ell).nodup _
  have hR : R.Nodup := nodup_select (vertexSets ell).nodup _
  have hMap : (L.map (movedSet F u v)).Nodup := by
    apply nodup_map_on _ hL
    exact fun A hA B hB h => movedSet_inj_on huv (mem_select.mp hA).2 (mem_select.mp hB).2 h
  have hP : (L.map (movedSet F u v)).Perm R := by
    apply perm_of_mem_iff hMap hR
    intro A
    simp only [L,R,List.mem_map,mem_select,(vertexSets ell).full,true_and]
    exact (movedSet_image huv).symm
  unfold familyCard
  rw [count_length,count_length]
  change R.length = L.length
  simpa using hP.length_eq.symm

#print axioms ordinaryShift_preserves_size
#print axioms movedSet_card


def ShiftEndpointsDisjoint (p q : V × V) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- Schedule order is left to right: the first pair is shifted first. -/
def ordinaryShiftSequence (F : VS → Prop) : List (V × V) → VS → Prop
  | [] => F
  | (u,v)::xs => ordinaryShiftSequence (ordinaryShift F u v) xs

theorem ordinaryShift_noDouble_off {F : VS → Prop} {u v i j : V}
    (hPair : ShiftEndpointsDisjoint (u,v) (i,j))
    (h : ∀ A, F A → Has A i → ¬ Has A j) :
    ∀ A, ordinaryShift F u v A → Has A i → ¬ Has A j := by
  intro A hA hi hj
  rcases shift_origin hA with ho|ho
  · exact h A ho hi hj
  · exact h _ ho.2.2
      ((exchange_has_of_ne hPair.1.symm hPair.2.2.1.symm A).mpr hi)
      ((exchange_has_of_ne hPair.2.1.symm hPair.2.2.2.symm A).mpr hj)

theorem shiftSequence_intersects_retained (xs : List (V × V)) {F : VS → Prop} {P : V → Prop}
    (hdis : xs.Pairwise ShiftEndpointsDisjoint)
    (hneq : ∀ p ∈ xs, p.1 ≠ p.2)
    (hcoords : ∀ p ∈ xs, P p.1)
    (hPairs : ∀ p ∈ xs, ∀ A, F A → Has A p.1 → ¬ Has A p.2)
    (hF : IntersectingOn F P) :
    IntersectingOn (ordinaryShiftSequence F xs) (fun x => P x ∧ x ∉ xs.map Prod.snd) := by
  induction xs generalizing F P with
  | nil =>
    intro A hA B hB
    obtain ⟨x,hx,hAx,hBx⟩ := hF A hA B hB
    exact ⟨x,⟨hx,by simp⟩,hAx,hBx⟩
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp hdis
    have hp : (u,v) ∈ (u,v)::xs := List.mem_cons_self
    have h₁ := shift_intersects_drop_right (hneq _ hp) (hcoords _ hp) hF (hPairs _ hp)
    have hs : ∀ q ∈ xs, ∀ A, ordinaryShift F u v A → Has A q.1 → ¬ Has A q.2 := by
      intro q hq
      exact ordinaryShift_noDouble_off (hd _ hq) (hPairs _ (List.mem_cons_of_mem _ hq))
    have hc : ∀ q ∈ xs, P q.1 ∧ q.1 ≠ v := by
      intro q hq
      exact ⟨hcoords _ (List.mem_cons_of_mem _ hq), (hd q hq).2.2.1.symm⟩
    have hh := ih ht (fun q hq => hneq q (List.mem_cons_of_mem _ hq)) hc hs h₁
    intro A hA B hB
    obtain ⟨x,⟨⟨hx,hxv⟩,hxoff⟩,hAx,hBx⟩ := hh A hA B hB
    exact ⟨x,⟨hx,by simp [hxv,hxoff]⟩,hAx,hBx⟩

theorem shiftSequence_preserves_size (xs : List (V × V)) {F : VS → Prop}
    (hneq : ∀ p ∈ xs, p.1 ≠ p.2) :
    familyCard (ordinaryShiftSequence F xs) = familyCard F := by
  induction xs generalizing F with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    rw [ordinaryShiftSequence,ih (fun q hq => hneq q (List.mem_cons_of_mem _ hq)),
      ordinaryShift_preserves_size (hneq _ List.mem_cons_self)]

theorem shiftSequence_preserves_rank (xs : List (V × V)) {F : VS → Prop} {r : Nat}
    (hneq : ∀ p ∈ xs, p.1 ≠ p.2) (hF : ∀ A, F A → card A = r) :
    ∀ A, ordinaryShiftSequence F xs A → card A = r := by
  induction xs generalizing F with
  | nil => exact hF
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    apply ih (fun q hq => hneq q (List.mem_cons_of_mem _ hq))
    intro A hA
    obtain ⟨B,hB,rfl⟩ := (movedSet_image (hneq _ List.mem_cons_self)).mp hA
    rw [movedSet_card,hF B hB]

#print axioms shiftSequence_intersects_retained
#print axioms shiftSequence_preserves_size

end General.Strict
