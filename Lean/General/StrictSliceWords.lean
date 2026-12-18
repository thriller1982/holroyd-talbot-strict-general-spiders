module

/- SPDX-License-Identifier: MIT -/
public import General.StrictRunBridge

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

abbrev OccupiedIndex (S : VS) := {p : PairIndex ell // pairOccupied S p}

noncomputable def sliceWordSet (S : VS) (w : OccupiedIndex S → Bool) : VS :=
  ofPredicate fun v =>
    (∃ p : OccupiedIndex S, v = pairLeft p.val ∧ w p = false) ∨
    (∃ p : OccupiedIndex S, v = pairRight p.val ∧ w p = true) ∨
    (loneCoordinate v ∧ Has S v)

theorem sliceWordSet_left (S : VS) (w : OccupiedIndex S → Bool) (p : PairIndex ell) :
    Has (sliceWordSet S w) (pairLeft p) ↔ ∃ h : pairOccupied S p, w ⟨p,h⟩ = false := by
  rw [sliceWordSet,ofPredicate_has]
  constructor
  · rintro (⟨⟨q,hq⟩,he,hw⟩ | ⟨q,he,_⟩ | ⟨hl,_⟩)
    · have h := pairLeft_injective he
      change p = q at h
      subst q
      exact ⟨hq,hw⟩
    · exact (cross_pair_left_right p q.val he).elim
    · exact ((hl p).1 rfl).elim
  · rintro ⟨h,hw⟩
    exact Or.inl ⟨⟨p,h⟩,rfl,hw⟩

theorem sliceWordSet_right (S : VS) (w : OccupiedIndex S → Bool) (p : PairIndex ell) :
    Has (sliceWordSet S w) (pairRight p) ↔ ∃ h : pairOccupied S p, w ⟨p,h⟩ = true := by
  rw [sliceWordSet,ofPredicate_has]
  constructor
  · rintro (⟨q,he,_⟩ | ⟨⟨q,hq⟩,he,hw⟩ | ⟨hl,_⟩)
    · exact (cross_pair_left_right q.val p he.symm).elim
    · have h := pairRight_injective he
      change p = q at h
      subst q
      exact ⟨hq,hw⟩
    · exact ((hl p).2 rfl).elim
  · rintro ⟨h,hw⟩
    exact Or.inr (Or.inl ⟨⟨p,h⟩,rfl,hw⟩)

theorem sliceWordSet_lone (S : VS) (w : OccupiedIndex S → Bool) {v : V}
    (hl : loneCoordinate v) : Has (sliceWordSet S w) v ↔ Has S v := by
  rw [sliceWordSet,ofPredicate_has]
  constructor
  · rintro (⟨p,he,_⟩ | ⟨p,he,_⟩ | ⟨_,h⟩)
    · exact ((hl p.val).1 he).elim
    · exact ((hl p.val).2 he).elim
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨hl,h⟩)

theorem sliceWordSet_injective (S : VS) : Function.Injective (sliceWordSet S) := by
  intro w z he
  funext p
  have h : w p = true ↔ z p = true := by
    have h' := congrArg (fun T => Has T (pairRight p.val)) he
    apply Iff.of_eq
    rwa [sliceWordSet_right,sliceWordSet_right,
      (show (∃ h : pairOccupied S p.val, w ⟨p.val,h⟩ = true) ↔ w p = true from
        ⟨fun ⟨_,hw⟩ => hw,fun hw => ⟨p.property,hw⟩⟩),
      (show (∃ h : pairOccupied S p.val, z ⟨p.val,h⟩ = true) ↔ z p = true from
        ⟨fun ⟨_,hz⟩ => hz,fun hz => ⟨p.property,hz⟩⟩)] at h'
  cases hw : w p <;> cases hz : z p <;> simp_all


theorem sliceWordSet_has_left (S : VS) (w : OccupiedIndex S → Bool) (p : OccupiedIndex S) :
    Has (sliceWordSet S w) (pairLeft p.val) ↔ w p = false :=
  (sliceWordSet_left S w p.val).trans ⟨fun ⟨_,h⟩ => h,fun h => ⟨p.property,h⟩⟩

theorem sliceWordSet_has_right (S : VS) (w : OccupiedIndex S → Bool) (p : OccupiedIndex S) :
    Has (sliceWordSet S w) (pairRight p.val) ↔ w p = true :=
  (sliceWordSet_right S w p.val).trans ⟨fun ⟨_,h⟩ => h,fun h => ⟨p.property,h⟩⟩

theorem sliceWordSet_flip (S : VS) (w : OccupiedIndex S → Bool) (p : OccupiedIndex S) :
    exchange (pairLeft p.val) (pairRight p.val) (sliceWordSet S w) =
      sliceWordSet S (Function.update w p (!w p)) := by
  classical
  apply vertexSet_ext
  intro v
  by_cases hl : v = pairLeft p.val
  · subst v
    rw [exchange_has_left,sliceWordSet_has_right,sliceWordSet_has_left,Function.update_self]
    cases w p <;> decide
  by_cases hr : v = pairRight p.val
  · subst v
    rw [exchange_has_right (pair_ne p.val),sliceWordSet_has_left,sliceWordSet_has_right,Function.update_self]
    cases w p <;> decide
  rw [exchange_has_of_ne hl hr]
  simp only [sliceWordSet,ofPredicate_has]
  constructor
  · rintro (⟨q,he,hw⟩ | ⟨q,he,hw⟩ | hs)
    · have hq : q ≠ p := fun h => hl (h ▸ he)
      exact Or.inl ⟨q,he,(Function.update_of_ne hq _ _).trans hw⟩
    · have hq : q ≠ p := fun h => hr (h ▸ he)
      exact Or.inr (Or.inl ⟨q,he,(Function.update_of_ne hq _ _).trans hw⟩)
    · exact Or.inr (Or.inr hs)
  · rintro (⟨q,he,hw⟩ | ⟨q,he,hw⟩ | hs)
    · have hq : q ≠ p := fun h => hl (h ▸ he)
      exact Or.inl ⟨q,he,(Function.update_of_ne hq _ _).symm.trans hw⟩
    · have hq : q ≠ p := fun h => hr (h ▸ he)
      exact Or.inr (Or.inl ⟨q,he,(Function.update_of_ne hq _ _).symm.trans hw⟩)
    · exact Or.inr (Or.inr hs)

theorem sliceWordSet_shift_present (S : VS) (p : OccupiedIndex S)
    (F : (OccupiedIndex S → Bool) → Prop) :
    ordinaryShift (RunProducts.push (sliceWordSet S) F) (pairLeft p.val) (pairRight p.val) =
      RunProducts.push (sliceWordSet S)
        (RunProducts.shift (fun w => w p = true) (fun w => Function.update w p (!w p)) F) := by
  classical
  rw [ordinaryShift_eq_runShift (pair_ne p.val)]
  apply RunProducts.shift_push _ (sliceWordSet_injective S) _ _ _ _
  · intro w
    rw [sliceWordSet_has_left,sliceWordSet_has_right]
    exact and_iff_right_of_imp (by cases w p <;> simp)
  · intro w
    exact sliceWordSet_flip S w p

theorem sliceWordSet_shift_missing (S : VS) (p : PairIndex ell)
    (hp : ¬pairOccupied S p) (F : (OccupiedIndex S → Bool) → Prop) :
    ordinaryShift (RunProducts.push (sliceWordSet S) F) (pairLeft p) (pairRight p) =
      RunProducts.push (sliceWordSet S) F := by
  rw [ordinaryShift_eq_runShift (pair_ne p)]
  apply RunProducts.shift_inactive
  rintro _ ⟨w,_,rfl⟩ h
  obtain ⟨h',_⟩ := (sliceWordSet_right S w p).mp h.2
  exact hp h'

noncomputable def runSliceWords (S : VS) : List (PairIndex ell) →
    ((OccupiedIndex S → Bool) → Prop) → (OccupiedIndex S → Bool) → Prop
  | [], F => F
  | p :: ps, F => by
    classical
    exact if h : pairOccupied S p then
      runSliceWords S ps (RunProducts.shift (fun w => w ⟨p,h⟩ = true)
        (fun w => Function.update w ⟨p,h⟩ (!w ⟨p,h⟩)) F)
    else runSliceWords S ps F

theorem sliceWordSet_shift_schedule (S : VS) (ps : List (PairIndex ell))
    (F : (OccupiedIndex S → Bool) → Prop) :
    ordinaryShiftSequence (RunProducts.push (sliceWordSet S) F) (ps.map pairCoordinates) =
      RunProducts.push (sliceWordSet S) (runSliceWords S ps F) := by
  classical
  induction ps generalizing F with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,pairCoordinates,ordinaryShiftSequence,runSliceWords]
    by_cases h : pairOccupied S p
    · rw [dite_eq_left h, sliceWordSet_shift_present S ⟨p,h⟩, ih]
    · rw [dite_eq_right h, sliceWordSet_shift_missing S p h, ih]

theorem sliceWordSet_sameSlice (S : VS) (w : OccupiedIndex S → Bool) :
    sameShiftSlice (sliceWordSet S w) S := by
  refine ⟨fun p => ?_, fun _ hx => sliceWordSet_lone S w hx⟩
  change (Has _ (pairLeft p) ∨ Has _ (pairRight p)) ↔ pairOccupied S p
  constructor
  · rintro (hl|hr)
    · exact ((sliceWordSet_left S w p).mp hl).1
    · exact ((sliceWordSet_right S w p).mp hr).1
  · intro hp
    cases h : w ⟨p,hp⟩
    · exact Or.inl ((sliceWordSet_left S w p).mpr ⟨hp,h⟩)
    · exact Or.inr ((sliceWordSet_right S w p).mpr ⟨hp,h⟩)

theorem exists_sliceWordSet {S A : VS} (hs : sameShiftSlice A S)
    (hn : ∀ p : PairIndex ell, ¬ (Has A (pairLeft p) ∧ Has A (pairRight p))) :
    ∃ w : OccupiedIndex S → Bool, sliceWordSet S w = A := by
  classical
  let w : OccupiedIndex S → Bool := fun p => decide (Has A (pairRight p.val))
  refine ⟨w, vertexSet_ext ?_⟩
  intro v
  by_cases hL : ∃ p, v = pairLeft p
  · obtain ⟨p,rfl⟩ := hL
    rw [sliceWordSet_left]
    constructor
    · rintro ⟨hp,hw⟩
      have hnr : ¬ Has A (pairRight p) := by simpa [w] using hw
      exact ((hs.1 p).mpr hp).resolve_right hnr
    · intro ha
      exact ⟨(hs.1 p).mp (Or.inl ha),by simpa [w] using fun hr => hn p ⟨ha,hr⟩⟩
  by_cases hR : ∃ p, v = pairRight p
  · obtain ⟨p,rfl⟩ := hR
    rw [sliceWordSet_right]
    constructor
    · rintro ⟨hp,hw⟩
      simpa [w] using hw
    · intro ha
      exact ⟨(hs.1 p).mp (Or.inr ha),by simpa [w] using ha⟩
  have hl : loneCoordinate v := fun p => ⟨fun h => hL ⟨p,h⟩,fun h => hR ⟨p,h⟩⟩
  exact (sliceWordSet_lone S w hl).trans (hs.2 v hl).symm

theorem independent_slice_push (S : VS) :
    (fun A => Independent A ∧ sameShiftSlice A S) =
      RunProducts.push (sliceWordSet S) (fun w => Independent (sliceWordSet S w)) := by
  funext A
  apply propext
  constructor
  · rintro ⟨hi,hs⟩
    obtain ⟨w,rfl⟩ := exists_sliceWordSet hs (occupied_pair_no_double_before hi)
    exact ⟨w,hi,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨hw,sliceWordSet_sameSlice S w⟩

/-- Actual shifted ambient members in a slice are precisely the Boolean
    words produced by the occupied-pair schedule. -/
theorem spiderShift_sliceWord (S A : VS) :
    ordinaryShiftSequence Independent (spiderPairs ell) A ∧ sameShiftSlice A S ↔
      ∃ w, runSliceWords S (spiderPairIndices ell)
          (fun z => Independent (sliceWordSet S z)) w ∧ sliceWordSet S w = A := by
  rw [← spiderShifts_on_slice,independent_slice_push,spiderPairs,sliceWordSet_shift_schedule]
  rfl

theorem spiderShift_rank (r : ℕ) (A : VS) :
    ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell) A ↔
      ordinaryShiftSequence Independent (spiderPairs ell) A ∧ card A = r := by
  apply shiftSequence_commutes_invariant
  intro p _ X
  rw [exchange_card]

#print axioms spiderShift_sliceWord
#print axioms spiderShift_rank

end General.Strict
