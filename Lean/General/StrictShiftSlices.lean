module

/- SPDX-License-Identifier: MIT -/
public import General.StrictSpiderPairs

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

def pairOccupied (A : VS) (p : PairIndex ell) : Prop :=
  Has A (pairLeft p) ∨ Has A (pairRight p)

def loneCoordinate (x : V) : Prop :=
  ∀ p : PairIndex ell, x ≠ pairLeft p ∧ x ≠ pairRight p

/-- The immutable data for a slice: occupied pairs and all coordinates
    that belong to no pair, including the hub and terminal singles. -/
def sameShiftSlice (A B : VS) : Prop :=
  (∀ p, pairOccupied A p ↔ pairOccupied B p) ∧
    ∀ x, loneCoordinate x → (Has A x ↔ Has B x)

theorem exchange_shiftSlice (p : PairIndex ell) (A : VS) :
    sameShiftSlice (exchange (pairLeft p) (pairRight p) A) A := by
  refine ⟨?_,?_⟩
  · intro q
    unfold pairOccupied
    by_cases h : p=q
    · subst q
      rw [exchange_has_left,exchange_has_right (pair_ne p)]
      exact or_comm
    · have hd := disjoint_pairCoordinates h
      change pairLeft p ≠ pairLeft q ∧ pairLeft p ≠ pairRight q ∧ pairRight p ≠ pairLeft q ∧ pairRight p ≠ pairRight q at hd
      rw [exchange_has_of_ne hd.1.symm hd.2.2.1.symm,
        exchange_has_of_ne hd.2.1.symm hd.2.2.2.symm]
  · intro x hx
    exact exchange_has_of_ne (hx p).1 (hx p).2 A

theorem shiftSlice_trans {A B C : VS} (h : sameShiftSlice A B) (h' : sameShiftSlice B C) :
    sameShiftSlice A C :=
  ⟨fun p => (h.1 p).trans (h'.1 p),fun x hx => (h.2 x hx).trans (h'.2 x hx)⟩

theorem shiftSlice_symm {A B : VS} (h : sameShiftSlice A B) : sameShiftSlice B A :=
  ⟨fun p => (h.1 p).symm,fun x hx => (h.2 x hx).symm⟩

theorem shiftSequence_commutes_invariant {F R : VS → Prop} (xs : List (V × V))
    (h : ∀ p ∈ xs, ∀ A, R (exchange p.1 p.2 A) ↔ R A) :
    ∀ A, ordinaryShiftSequence (fun X => F X ∧ R X) xs A ↔ ordinaryShiftSequence F xs A ∧ R A := by
  induction xs generalizing F with
  | nil => intro A; rfl
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    have h0 : ordinaryShift (fun X => F X ∧ R X) u v =
        fun A => ordinaryShift F u v A ∧ R A := by
      funext A
      exact propext (shift_commutes_with_invariant (h _ List.mem_cons_self))
    intro A
    rw [ordinaryShiftSequence,h0]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) A

/-- Actual spider pair shifts can be performed independently inside each
    fixed occupancy, hub and singleton slice. -/
theorem spiderShifts_on_slice (F : VS → Prop) (S A : VS) :
    ordinaryShiftSequence (fun X => F X ∧ sameShiftSlice X S) (spiderPairs ell) A ↔
      ordinaryShiftSequence F (spiderPairs ell) A ∧ sameShiftSlice A S := by
  apply shiftSequence_commutes_invariant
  intro p hp X
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  have he := exchange_shiftSlice q X
  exact ⟨shiftSlice_trans (shiftSlice_symm he),shiftSlice_trans he⟩

theorem slice_retains_hub {A S : VS} (h : sameShiftSlice A S) :
    Has A .centre ↔ Has S .centre :=
  h.2 _ (by
    rintro ⟨i,j⟩
    constructor
    · intro h'
      cases h'
    · intro h'
      cases h')

theorem occupied_pair_no_double_before {A : VS} (hA : Independent A)
    (p : PairIndex ell) : ¬ (Has A (pairLeft p) ∧ Has A (pairRight p)) :=
  fun h => hA h.1 h.2 (pair_edge p)

#print axioms spiderShifts_on_slice

end General.Strict
