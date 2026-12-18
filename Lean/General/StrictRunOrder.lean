module

/- SPDX-License-Identifier: MIT -/
public import General.StrictRunSchedule

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "VS" => VertexSet ell

theorem indices_pairwise_val (n : ℕ) :
    (indices n).Pairwise (fun i j => i.val < j.val) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [indices,List.pairwise_cons]
    refine ⟨?_,?_⟩
    · intro a ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      exact Nat.zero_lt_succ _
    · exact ih.map Fin.succ (fun x y h => Nat.succ_lt_succ h)

def PairBefore (p q : PairIndex ell) : Prop :=
  p.1.val < q.1.val ∨ p.1 = q.1 ∧ p.2.val < q.2.val

theorem spiderPairIndices_order :
    (spiderPairIndices ell).Pairwise PairBefore := by
  rw [spiderPairIndices,List.pairwise_flatMap]
  constructor
  · intro i _
    exact (indices_pairwise_val _).map _ (fun x y h => Or.inr ⟨rfl,h⟩)
  · apply (indices_pairwise_val m).imp
    intro i j h x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact Or.inl h

noncomputable def localCoordinate (S : VS) (j : SpiderRunStart S) (p : PairIndex ell) :
    Option (Fin (spiderRunLength S j)) := by
  classical
  exact if h : pairOccupied S p then
    let x := spiderRunEquiv S ⟨p,h⟩
    if e : x.1 = j then some (e ▸ x.2) else none
  else none

theorem localCoordinate_iff (S : VS) (j : SpiderRunStart S) (p : PairIndex ell)
    (a : Fin (spiderRunLength S j)) :
    localCoordinate S j p = some a ↔ ((spiderRunEquiv S).symm ⟨j,a⟩).val = p := by
  classical
  unfold localCoordinate
  by_cases h : pairOccupied S p
  · rw [dite_eq_left h]
    let x := spiderRunEquiv S ⟨p,h⟩
    change (if e : x.1 = j then some (e ▸ x.2) else none) = some a ↔ _
    have ht : ((spiderRunEquiv S).symm ⟨j,a⟩).val = p ↔ x = ⟨j,a⟩ := by
      constructor
      · intro he
        have hSub : (spiderRunEquiv S).symm ⟨j,a⟩ = ⟨p,h⟩ := Subtype.ext he
        exact (by simp [x,← hSub])
      · intro he
        have hh := congrArg (spiderRunEquiv S).symm he
        rw [show (spiderRunEquiv S).symm x = (⟨p,h⟩ : OccupiedIndex S) by simp [x]] at hh
        exact (congrArg Subtype.val hh).symm
    rw [ht]
    rcases hx : x with ⟨k,b⟩
    by_cases e : k = j
    · subst k
      simp
    · simp [e]
  · rw [dite_eq_right h]
    have hn : ((spiderRunEquiv S).symm ⟨j,a⟩).val ≠ p := by
      intro he
      exact h (he ▸ ((spiderRunEquiv S).symm ⟨j,a⟩).property)
    simp [hn]

theorem localCoordinate_order (S : VS) (j : SpiderRunStart S) :
    (spiderPairIndices ell).filterMap (localCoordinate S j) = indices (spiderRunLength S j) := by
  have hs : ((spiderPairIndices ell).filterMap (localCoordinate S j)).Pairwise
      (fun a b => a.val < b.val) := by
    rw [List.pairwise_filterMap]
    apply spiderPairIndices_order.imp
    intro p q hp a ha b hb
    rw [localCoordinate_iff] at ha hb
    rw [← ha,← hb] at hp
    unfold PairBefore at hp
    rcases hp with hh|⟨_,hh⟩
    · rw [spiderRunEquiv_inv_arm,spiderRunEquiv_inv_arm] at hh
      omega
    · rw [spiderRunEquiv_inv_position,spiderRunEquiv_inv_position] at hh
      omega
  have hn : ((spiderPairIndices ell).filterMap (localCoordinate S j)).Nodup :=
    hs.imp (fun h e => (Nat.ne_of_lt h) (congrArg Fin.val e))
  apply List.Perm.eq_of_pairwise (le := fun a b => a.val < b.val)
    (fun a b _ _ ha hb => (Nat.lt_asymm ha hb).elim) hs (indices_pairwise_val _)
  apply (List.perm_ext_iff_of_nodup hn (nodup_indices _)).mpr
  intro t
  refine ⟨fun _ => mem_indices t,fun _ => List.mem_filterMap.mpr ?_⟩
  let p := ((spiderRunEquiv S).symm ⟨j,t⟩).val
  exact ⟨p,pair_mem_indices p,(localCoordinate_iff S j p t).mpr rfl⟩

noncomputable def localShift {k : ℕ} (F : RunWords.Word k → Prop) (i : Fin k) :
    RunWords.Word k → Prop :=
  RunProducts.shift (fun w => w i = true) (RunWords.flipAt i) F

theorem runFactors_eq_localFold (S : VS) (ps : List (PairIndex ell))
    (F : (j : SpiderRunStart S) → RunWords.Word (spiderRunLength S j) → Prop)
    (j : SpiderRunStart S) :
    RunProducts.runFactors (runSteps S ps) F j =
      (ps.filterMap (localCoordinate S j)).foldl localShift (F j) := by
  classical
  induction ps generalizing F with
  | nil => rfl
  | cons p ps ih =>
    rw [runSteps,List.filterMap_cons]
    by_cases h : pairOccupied S p
    · rw [dite_eq_left h,RunProducts.runFactors,ih,localCoordinate,dite_eq_left h]
      have hStep : (runStep S ⟨p,h⟩).index = (spiderRunEquiv S ⟨p,h⟩).1 := rfl
      rcases hx : spiderRunEquiv S ⟨p,h⟩ with ⟨i,a⟩
      dsimp only
      by_cases e : i = j
      · subst i
        have hStep' : runStep S ⟨p,h⟩ =
            (⟨j,fun x => x a = true,RunWords.flipAt a⟩ :
              RunProducts.Step (fun k => RunWords.Word (spiderRunLength S k))) := by
          unfold runStep
          rw [hx]
        rw [hStep']
        simp [RunProducts.stepFamily,localShift]
      · have hn : (runStep S ⟨p,h⟩).index ≠ j := by simpa [hStep,hx] using e
        simp [e,RunProducts.stepFamily,hn]
    · rw [dite_eq_right h,localCoordinate,dite_eq_right h]
      exact ih F

theorem indices_values (k : ℕ) : (indices k).map Fin.val = List.range k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [indices,List.map_cons,List.map_map,List.range_succ_eq_map,← ih,List.map_map]
    rfl

noncomputable def localShiftNat (k : ℕ) (F : RunWords.Word k → Prop) (i : ℕ) :
    RunWords.Word k → Prop := by
  classical
  exact if h : i < k then localShift F ⟨i,h⟩ else F

theorem localShift_range (k i : ℕ) (F : RunWords.Word k → Prop) :
    (List.range i).foldl (localShiftNat k) F = RunWords.compressedPrefix k F i := by
  classical
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      localShiftNat,RunWords.compressedPrefix]
    by_cases H : i < k
    · rw [dite_eq_left H,dite_eq_left H]
      funext y
      unfold localShift RunProducts.shift RunWords.compressAt
      apply propext
      constructor <;> rintro ⟨x,hx,he⟩ <;> refine ⟨x,hx,?_⟩ <;>
        by_cases HH : x ⟨i,H⟩ = true ∧ ¬ RunWords.compressedPrefix k F i (RunWords.flipAt ⟨i,H⟩ x)
      all_goals first | simpa only [ite_eq_left HH] using he | simpa only [ite_eq_right HH] using he
    · rw [dite_eq_right H,dite_eq_right H]

theorem localShift_indices (k : ℕ) (F : RunWords.Word k → Prop) :
    (indices k).foldl localShift F = RunWords.compressedPrefix k F k := by
  classical
  rw [← localShift_range,← indices_values,List.foldl_map]
  have h : localShift (k := k) = fun G (x : Fin k) => localShiftNat k G x.val := by
    funext G x
    rw [localShiftNat,dite_eq_left x.isLt]
  rw [h]

theorem localShift_allLeft {k : ℕ} (L : List (Fin k)) :
    L.foldl localShift (fun (w : RunWords.Word k) => ∀ a, w a = false) =
      fun w => ∀ a, w a = false := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.foldl_cons]
    have h : localShift (fun (w : RunWords.Word k) => ∀ i, w i = false) a =
        fun w => ∀ i, w i = false := by
      unfold localShift
      apply RunProducts.shift_inactive
      intro w hw he
      exact Bool.noConfusion (he.symm.trans (hw a))
    rw [h,ih]

noncomputable def finalRunFamily (S : VS) (j : SpiderRunStart S) :
    RunWords.Word (spiderRunLength S j) → Prop := by
  classical
  exact if RunForced S j then fun w => ∀ a, w a = false else
    fun w => (∀ a, w a = false) ∨ ∃ a, w a = true ∧ ∀ b, b ≠ a → w b = false

theorem actual_run_final (S : VS) (j : SpiderRunStart S) :
    RunProducts.runFactors (runSteps S (spiderPairIndices ell)) (initialRunFamily S) j =
      finalRunFamily S j := by
  classical
  rw [runFactors_eq_localFold,localCoordinate_order,initialRunFamily,finalRunFamily]
  by_cases hh : RunForced S j
  · rw [ite_eq_left hh,ite_eq_left hh,localShift_allLeft]
  · rw [ite_eq_right hh,ite_eq_right hh,localShift_indices]
    funext w
    exact propext RunWords.compressedRun_final

/-- After all spider pair shifts, an ordinary occupied run has zero or
    one right letter; a forced terminal run has only left letters. -/
theorem spiderShift_exact_runWords (S A : VS)
    (hValid : ∀ i (h : ell i % 2 = 1), Has S .centre → ¬ Has S (terminalSingle i h)) :
    ordinaryShiftSequence Independent (spiderPairs ell) A ∧ sameShiftSlice A S ↔
      ∃ w, (∀ j, finalRunFamily S j (runWordAt S w j)) ∧ sliceWordSet S w = A := by
  rw [spiderShift_runFactors S A hValid]
  simp only [actual_run_final]

#print axioms spiderShift_exact_runWords

end General.Strict
