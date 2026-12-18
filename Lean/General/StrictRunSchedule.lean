module

/- SPDX-License-Identifier: MIT -/
public import General.StrictRunConstraints

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "VS" => VertexSet ell

abbrev RunWordProduct (S : VS) := (j : SpiderRunStart S) → RunWords.Word (spiderRunLength S j)

noncomputable def runWordEquiv (S : VS) : (OccupiedIndex S → Bool) ≃ RunWordProduct S where
  toFun := runWordAt S
  invFun z p := z (spiderRunEquiv S p).1 (spiderRunEquiv S p).2
  left_inv w := funext (runWordAt_roundtrip S w)
  right_inv z := by
    funext j t
    unfold runWordAt
    exact congrArg (fun q : Σ j : SpiderRunStart S, Fin (spiderRunLength S j) => z q.1 q.2)
      ((spiderRunEquiv S).apply_symm_apply ⟨j,t⟩)

noncomputable def runStep (S : VS) (p : OccupiedIndex S) :
    RunProducts.Step (fun j => RunWords.Word (spiderRunLength S j)) :=
  let q := spiderRunEquiv S p
  ⟨q.1,fun x => x q.2 = true,fun x => RunWords.flipAt q.2 x⟩

theorem flipAt_update {k : ℕ} (a : Fin k) (w : RunWords.Word k) :
    RunWords.flipAt a w = Function.update w a (!w a) := by
  funext t
  by_cases h : t = a
  · subst t
    simp [RunWords.flipAt]
  · have hh : t.val ≠ a.val := fun he => h (Fin.ext he)
    simp [RunWords.flipAt,hh,Function.update_of_ne h]

theorem runWordEquiv_update (S : VS) (w : OccupiedIndex S → Bool) (p : OccupiedIndex S) :
    runWordEquiv S (Function.update w p (!w p)) =
      Function.update (runWordEquiv S w) (runStep S p).index
        ((runStep S p).flip ((runWordEquiv S w) (runStep S p).index)) := by
  classical
  let q := spiderRunEquiv S p
  funext j a
  change Function.update w p (!w p) ((spiderRunEquiv S).symm ⟨j,a⟩) =
    Function.update (runWordEquiv S w) q.1
      (RunWords.flipAt q.2 ((runWordEquiv S w) q.1)) j a
  by_cases hj : j = q.1
  · subst j
    rw [Function.update_self,flipAt_update]
    by_cases ha : a = q.2
    · subst a
      rw [Function.update_self]
      have h : (spiderRunEquiv S).symm ⟨q.1,q.2⟩ = p := by
        simp [q]
      change Function.update w p (!w p) ((spiderRunEquiv S).symm ⟨q.1,q.2⟩) =
        !w ((spiderRunEquiv S).symm ⟨q.1,q.2⟩)
      rw [h,Function.update_self]
    · have h : (spiderRunEquiv S).symm ⟨q.1,a⟩ ≠ p := by
        intro he
        apply ha
        have hq : (⟨q.1,a⟩ : Σ j : SpiderRunStart S, Fin (spiderRunLength S j)) = q :=
          by simpa [q] using congrArg (spiderRunEquiv S) he
        change (⟨q.1,a⟩ : Σ j : SpiderRunStart S, Fin (spiderRunLength S j)) = ⟨q.1,q.2⟩ at hq
        exact heq_iff_eq.mp (Sigma.ext_iff.mp hq).2
      rw [Function.update_of_ne h,Function.update_of_ne ha]
      rfl
  · have h : (spiderRunEquiv S).symm ⟨j,a⟩ ≠ p := by
      intro he
      apply hj
      have hq : (⟨j,a⟩ : Σ j : SpiderRunStart S, Fin (spiderRunLength S j)) = q :=
        by simpa [q] using congrArg (spiderRunEquiv S) he
      exact congrArg Sigma.fst hq
    rw [Function.update_of_ne h,Function.update_of_ne hj]
    rfl

noncomputable def runSteps (S : VS) : List (PairIndex ell) →
    List (RunProducts.Step (fun j => RunWords.Word (spiderRunLength S j)))
  | [] => []
  | p :: ps => by
    classical
    exact if h : pairOccupied S p then runStep S ⟨p,h⟩ :: runSteps S ps else runSteps S ps

theorem runStep_push (S : VS) (p : OccupiedIndex S) (F : (OccupiedIndex S → Bool) → Prop) :
    let s := runStep S p
    RunProducts.shift (fun x => s.active (x s.index))
      (fun x => Function.update x s.index (s.flip (x s.index)))
      (RunProducts.push (runWordEquiv S) F) =
      RunProducts.push (runWordEquiv S) (RunProducts.shift (fun w => w p = true)
        (fun w => Function.update w p (!w p)) F) := by
  dsimp only
  apply RunProducts.shift_push _ (runWordEquiv S).injective _ _ _ _
  · intro w
    change runWordAt S w (spiderRunEquiv S p).1 (spiderRunEquiv S p).2 = true ↔ w p = true
    rw [runWordAt_roundtrip]
  · intro w
    exact (runWordEquiv_update S w p).symm

theorem runSteps_push (S : VS) (ps : List (PairIndex ell)) (F : (OccupiedIndex S → Bool) → Prop) :
    RunProducts.run (runSteps S ps) (RunProducts.push (runWordEquiv S) F) =
      RunProducts.push (runWordEquiv S) (runSliceWords S ps F) := by
  classical
  induction ps generalizing F with
  | nil => rfl
  | cons p ps ih =>
    rw [runSteps,runSliceWords]
    by_cases h : pairOccupied S p
    · rw [dite_eq_left h,dite_eq_left h,RunProducts.run,runStep_push,ih]
    · rw [dite_eq_right h,dite_eq_right h,ih]

theorem push_runWord_initial (S : VS)
    (hValid : ∀ i (h : ell i % 2 = 1), Has S .centre → ¬ Has S (terminalSingle i h)) :
    RunProducts.push (runWordEquiv S) (fun w => Independent (sliceWordSet S w)) =
      fun z => ∀ j, initialRunFamily S j (z j) := by
  funext z
  apply propext
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ((independent_iff_initialRunFamily S w).mp hw).2
  · intro hz
    refine ⟨(runWordEquiv S).symm z,?_ ,(runWordEquiv S).apply_symm_apply z⟩
    refine (independent_iff_initialRunFamily S _).mpr ⟨hValid,?_⟩
    change ∀ j, initialRunFamily S j ((runWordEquiv S) ((runWordEquiv S).symm z) j)
    rw [Equiv.apply_symm_apply]
    exact hz

/-- Exact factorization of the shifted ambient family into the local
    schedules associated with its consecutive occupied runs. -/
theorem spiderShift_runFactors (S A : VS)
    (hValid : ∀ i (h : ell i % 2 = 1), Has S .centre → ¬ Has S (terminalSingle i h)) :
    ordinaryShiftSequence Independent (spiderPairs ell) A ∧ sameShiftSlice A S ↔
      ∃ w, (∀ j, RunProducts.runFactors (runSteps S (spiderPairIndices ell))
        (initialRunFamily S) j (runWordAt S w j)) ∧ sliceWordSet S w = A := by
  rw [spiderShift_sliceWord]
  have hEq := runSteps_push S (spiderPairIndices ell)
    (fun w => Independent (sliceWordSet S w))
  rw [push_runWord_initial S hValid,RunProducts.run_product] at hEq
  have h (w : OccupiedIndex S → Bool) :
      runSliceWords S (spiderPairIndices ell) (fun z => Independent (sliceWordSet S z)) w ↔
        ∀ j, RunProducts.runFactors (runSteps S (spiderPairIndices ell)) (initialRunFamily S) j
          (runWordAt S w j) := by
    constructor
    · intro hw
      have hh : RunProducts.push (runWordEquiv S)
        (runSliceWords S (spiderPairIndices ell) (fun z => Independent (sliceWordSet S z)))
        (runWordEquiv S w) := ⟨w,hw,rfl⟩
      rw [← hEq] at hh
      exact hh
    · intro hw
      have hh : RunProducts.push (runWordEquiv S)
        (runSliceWords S (spiderPairIndices ell) (fun z => Independent (sliceWordSet S z)))
        (runWordEquiv S w) := by
        rw [← hEq]
        exact hw
      obtain ⟨z,hz,he⟩ := hh
      exact (runWordEquiv S).injective he ▸ hz
  exact exists_congr fun w => and_congr_left (fun _ => h w)

#print axioms runSteps_push
#print axioms spiderShift_runFactors

end General.Strict
