module

/- SPDX-License-Identifier: MIT -/
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace General.Strict.RunProducts

/-- Push a family forward by a directed shift, retaining a member if its
    exchanged point is already present in the same family. -/
noncomputable def shift {X : Type*} (active : X → Prop) (flip : X → X)
    (F : X → Prop) (y : X) : Prop := by
  classical
  exact ∃ x, F x ∧ (if active x ∧ ¬ F (flip x) then flip x else x) = y

theorem shift_product {I : Type*} [DecidableEq I] {X : I → Type*} (i : I)
    (active : X i → Prop) (flip : X i → X i) (F : (j : I) → X j → Prop)
    (y : (j : I) → X j) :
    shift (fun x => active (x i)) (fun x => Function.update x i (flip (x i)))
        (fun x => ∀ j, F j (x j)) y ↔
      shift active flip (F i) (y i) ∧ ∀ j, j ≠ i → F j (y j) := by
  classical
  have exchange_mem (x : (j : I) → X j) (hx : ∀ j, F j (x j)) :
      (∀ j, F j (Function.update x i (flip (x i)) j)) ↔ F i (flip (x i)) := by
    constructor
    · intro h
      simpa using h i
    · intro h j
      by_cases e : j = i
      · subst j
        simpa using h
      · simpa [Function.update_of_ne e] using hx j
  constructor
  · rintro ⟨x,hx,he⟩
    have he' : (if active (x i) ∧ ¬ F i (flip (x i))
          then Function.update x i (flip (x i)) else x) = y := by
      simpa only [exchange_mem x hx] using he
    by_cases hm : active (x i) ∧ ¬ F i (flip (x i))
    · rw [ite_eq_left hm] at he'
      rw [← he']
      exact ⟨⟨x i,hx i,by simp [hm]⟩,fun j hj => by simpa [Function.update_of_ne hj] using hx j⟩
    · rw [ite_eq_right hm] at he'
      rw [← he']
      exact ⟨⟨x i,hx i,ite_eq_right hm⟩,fun j _ => hx j⟩
  · rintro ⟨⟨z,hz,he⟩,hy⟩
    let x := Function.update y i z
    have hxi : x i = z := Function.update_self _ _ _
    have hxj (j : I) (hj : j ≠ i) : x j = y j := Function.update_of_ne hj _ _
    have hx (j : I) : F j (x j) := by
      by_cases e : j = i
      · subst j
        simpa [hxi] using hz
      · rw [hxj j e]
        exact hy j e
    refine ⟨x,hx,?_⟩
    change (if active (x i) ∧ ¬ (∀ j, F j (Function.update x i (flip (x i)) j)) then Function.update x i (flip (x i)) else x) = y
    rw [exchange_mem x hx,hxi]
    by_cases hm : active z ∧ ¬ F i (flip z)
    · rw [ite_eq_left hm] at he ⊢
      funext j
      by_cases e : j = i
      · subst j
        simpa using he
      · rw [Function.update_of_ne e,hxj j e]
    · rw [ite_eq_right hm] at he ⊢
      funext j
      by_cases e : j = i
      · subst j
        exact hxi.trans he
      · exact hxj j e

/-- A list of local shifts with arbitrary interleaving of disjoint factors. -/
structure Step {I : Type*} (X : I → Type*) where
  index : I
  active : X index → Prop
  flip : X index → X index

noncomputable def run {I : Type*} [DecidableEq I] {X : I → Type*} :
    List (Step X) → (((j : I) → X j) → Prop) → ((j : I) → X j) → Prop
  | [], F => F
  | s :: ss, F => run ss (shift (fun x => s.active (x s.index))
      (fun x => Function.update x s.index (s.flip (x s.index))) F)

noncomputable def stepFamily {I : Type*} [DecidableEq I] {X : I → Type*}
    (s : Step X) (F : (j : I) → X j → Prop) (j : I) : X j → Prop :=
  if h : s.index = j then h ▸ shift s.active s.flip (F s.index) else F j

noncomputable def runFactors {I : Type*} [DecidableEq I] {X : I → Type*} :
    List (Step X) → ((j : I) → X j → Prop) → (j : I) → X j → Prop
  | [], F => F
  | s :: ss, F => runFactors ss (stepFamily s F)

theorem shift_stepFamily {I : Type*} [DecidableEq I] {X : I → Type*}
    (s : Step X) (F : (j : I) → X j → Prop) :
    shift (fun x => s.active (x s.index))
        (fun x => Function.update x s.index (s.flip (x s.index)))
        (fun x => ∀ j, F j (x j)) = fun x => ∀ j, stepFamily s F j (x j) := by
  funext x
  apply propext
  rw [shift_product]
  constructor
  · rintro ⟨hi,hrest⟩ j
    by_cases h : s.index = j
    · subst j
      simpa [stepFamily] using hi
    · simpa only [stepFamily,dite_eq_right h] using hrest j (Ne.symm h)
  · intro h
    exact ⟨by simpa [stepFamily] using h s.index,
      fun j hj => by simpa only [stepFamily,dite_eq_right (Ne.symm hj)] using h j⟩

theorem run_product {I : Type*} [DecidableEq I] {X : I → Type*}
    (ss : List (Step X)) (F : (j : I) → X j → Prop) :
    run ss (fun x => ∀ j, F j (x j)) = fun x => ∀ j, runFactors ss F j (x j) := by
  induction ss generalizing F with
  | nil => rfl
  | cons s ss ih => rw [run,runFactors,shift_stepFamily,ih]

def push {X Y : Type*} (e : X → Y) (F : X → Prop) (y : Y) : Prop :=
  ∃ x, F x ∧ e x = y

/-- Transfer the family shift through a faithful encoding.  No assertion
    outside the image is needed in either direction. -/
theorem shift_push {X Y : Type*} (e : X → Y) (he : Function.Injective e)
    (active : X → Prop) (ea : Y → Prop) (flip : X → X) (ef : Y → Y)
    (ha : ∀ x, ea (e x) ↔ active x) (hf : ∀ x, ef (e x) = e (flip x))
    (F : X → Prop) :
    shift ea ef (push e F) = push e (shift active flip F) := by
  classical
  funext y
  apply propext
  have hm (x : X) : push e F (e x) ↔ F x := by
    constructor
    · rintro ⟨z,hz,h⟩
      exact he h ▸ hz
    · intro hx
      exact ⟨x,hx,rfl⟩
  have hite (x : X) :
      (if ea (e x) ∧ ¬ push e F (ef (e x)) then ef (e x) else e x) =
        e (if active x ∧ ¬ F (flip x) then flip x else x) := by
    rw [ha,hf,hm]
    split <;> rfl
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    exact ⟨_,⟨x,hx,rfl⟩,(hite x).symm.trans h⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    exact ⟨e x,⟨x,hx,rfl⟩,(hite x).trans h⟩

/-- If activity is always absent, a shift is the identity. -/
theorem shift_inactive {X : Type*} (active : X → Prop) (flip : X → X)
    (F : X → Prop) (h : ∀ x, F x → ¬ active x) : shift active flip F = F := by
  classical
  funext y
  apply propext
  constructor
  · rintro ⟨x,hx,he⟩
    rw [ite_eq_right (fun hc => h x hx hc.1)] at he
    exact he ▸ hx
  · intro hy
    exact ⟨y,hy,ite_eq_right (fun hc => h y hy hc.1)⟩

#print axioms run_product
#print axioms shift_push

end General.Strict.RunProducts
