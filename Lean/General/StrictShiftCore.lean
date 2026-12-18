module

/- SPDX-License-Identifier: MIT -/
public import Paired.Counting

@[expose] public section

namespace General.Strict

open PairSeat

/-- A chain of admissible disjoint-tail steps. -/
inductive TailChain {Tail : Type} (step : Tail → Tail → Prop) : Tail → Tail → Prop
  | refl (a : Tail) : TailChain step a a
  | cons {a b c} : step a b → TailChain step b c → TailChain step a c

/-- Section 6, propagation of the source-side mark along the disjointness graph. -/
theorem mark_eq_of_chain {Tail : Type} {step : Tail → Tail → Prop}
    (mark : Tail → Bool) (agree : ∀ ⦃a b⦄, step a b → mark a = mark b)
    {a b : Tail} (h : TailChain step a b) : mark a = mark b := by
  induction h with
  | refl => rfl
  | cons hStep _ ih => exact (agree hStep).trans ih

/-- A reversible shift into a common point leaves only one occupied side
    for each active one-endpoint tail. When the marked tails connect, the
    earlier family has a common endpoint. Both-endpoint sets cause no
    additional constraint. This is the marking step, not a proof of
    connectivity for a particular graph. -/
theorem one_side_of_connected_marks {Tail : Type}
    {active oldLeft oldRight : Tail → Prop} {step : Tail → Tail → Prop}
    (root : Tail) (hroot : active root)
    (hLeft : ∀ a, oldLeft a → active a)
    (hRight : ∀ a, oldRight a → active a)
    (hUnique : ∀ a, active a → (oldLeft a ∨ oldRight a) ∧ ¬ (oldLeft a ∧ oldRight a))
    (hEdge : ∀ ⦃a b⦄, step a b → active a ∧ active b)
    (hNoMix : ∀ ⦃a b⦄, step a b →
      ¬ (oldLeft a ∧ oldRight b) ∧ ¬ (oldRight a ∧ oldLeft b))
    (hConnected : ∀ a, active a → TailChain step root a) :
    (∀ a, ¬ oldLeft a) ∨ ∀ a, ¬ oldRight a := by
  classical
  let mark : Tail → Bool := fun a => decide (oldLeft a)
  have agree : ∀ ⦃a b⦄, step a b → mark a = mark b := by
    intro a b hab
    obtain ⟨ha, hb⟩ := hEdge hab
    cases (hUnique a ha).1 with
    | inl al =>
      cases (hUnique b hb).1 with
      | inl bl => simp [mark, al, bl]
      | inr br => exact False.elim ((hNoMix hab).1 ⟨al, br⟩)
    | inr ar =>
      cases (hUnique b hb).1 with
      | inl bl => exact False.elim ((hNoMix hab).2 ⟨ar, bl⟩)
      | inr br =>
        have na : ¬ oldLeft a := fun h => (hUnique a ha).2 ⟨h, ar⟩
        have nb : ¬ oldLeft b := fun h => (hUnique b hb).2 ⟨h, br⟩
        simp [mark, na, nb]
  have same (a : Tail) (ha : active a) : mark root = mark a :=
    mark_eq_of_chain mark agree (hConnected a ha)
  cases (hUnique root hroot).1 with
  | inl hl =>
    right
    intro a hr
    have hn : ¬ oldLeft a := fun h => (hUnique a (hRight a hr)).2 ⟨h, hr⟩
    have := same a (hRight a hr)
    simp [mark, hl, hn] at this
  | inr hr =>
    left
    intro a hl
    have hn : ¬ oldLeft root := fun h => (hUnique root hroot).2 ⟨h, hr⟩
    have := same a (hLeft a hl)
    simp [mark, hn, hl] at this

/-- Section 6: equality of weights cannot omit an eligible positive-weight
    trace when every selected trace is eligible. -/
theorem positive_member_of_weight_eq {Trace : Type} {xs : List Trace}
    {selected eligible : Trace → Prop} {weight : Trace → Nat}
    (hsub : ∀ a ∈ xs, selected a → eligible a)
    (heq : total (select xs selected) weight = total (select xs eligible) weight)
    {a : Trace} (ha : a ∈ xs) (hel : eligible a) (hpos : 0 < weight a) :
    selected a := by
  classical
  apply Classical.byContradiction
  intro hnot
  simp only [total_select] at heq
  have ht := total_lt (xs := xs)
    (f := fun b => indicator (selected b) * weight b)
    (g := fun b => indicator (eligible b) * weight b)
    (by
      intro b hb
      by_cases hs : selected b
      · simp [indicator, hs, hsub b hb hs]
      · simp [indicator, hs])
    ⟨a, ha, by simpa [indicator, hnot, hel] using hpos⟩
  exact Nat.not_lt_of_ge (Nat.le_of_eq heq.symm) ht

#print axioms mark_eq_of_chain
#print axioms one_side_of_connected_marks
#print axioms positive_member_of_weight_eq

end General.Strict
