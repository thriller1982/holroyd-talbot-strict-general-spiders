module

/- SPDX-License-Identifier: MIT -/
public import General.StrictRunOrder
public import General.StrictRunGapBridge

@[expose] public section

namespace General.Strict

open PairSeat OccupiedRuns
open RunWords

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "VS" => VertexSet ell

noncomputable def armLeftTrace (S : VS) (w : OccupiedIndex S → Bool) (i : Fin m) :
    Finset (Fin (ell i / 2)) := by
  classical
  exact Finset.univ.filter (fun a => Has (sliceWordSet S w) (pairLeft ⟨i,a⟩))

noncomputable def armRightTrace (S : VS) (w : OccupiedIndex S → Bool) (i : Fin m) :
    Finset (Fin (ell i / 2)) := by
  classical
  exact Finset.univ.filter (fun a => Has (sliceWordSet S w) (pairRight ⟨i,a⟩))

theorem mem_armLeftTrace (S : VS) (w : OccupiedIndex S → Bool) (i : Fin m)
    (a : Fin (ell i/2)) :
    a ∈ armLeftTrace S w i ↔ ∃ h : pairOccupied S ⟨i,a⟩, w ⟨⟨i,a⟩,h⟩ = false := by
  classical
  simpa [armLeftTrace] using sliceWordSet_left S w ⟨i,a⟩

theorem mem_armRightTrace (S : VS) (w : OccupiedIndex S → Bool) (i : Fin m)
    (a : Fin (ell i/2)) :
    a ∈ armRightTrace S w i ↔ ∃ h : pairOccupied S ⟨i,a⟩, w ⟨⟨i,a⟩,h⟩ = true := by
  classical
  simpa [armRightTrace] using sliceWordSet_right S w ⟨i,a⟩

theorem disjoint_armTraces (S : VS) (w : OccupiedIndex S → Bool) (i : Fin m) :
    Disjoint (armLeftTrace S w i) (armRightTrace S w i) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨_,ha⟩ := (mem_armLeftTrace S w i a).mp ha
  obtain ⟨_,hb⟩ := (mem_armRightTrace S w i a).mp hb
  exact Bool.noConfusion (ha.symm.trans hb)

theorem armOccupancy_iff_trace (S : VS) (w : OccupiedIndex S → Bool) (i : Fin m)
    (t : ℕ) :
    armOccupancy S i t ↔ LRoccupied (armLeftTrace S w i) (armRightTrace S w i) t := by
  unfold armOccupancy LRoccupied
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨h,?_⟩
    cases he : w ⟨⟨i,⟨t,h⟩⟩,hh⟩
    · exact Or.inl ((mem_armLeftTrace S w i ⟨t,h⟩).mpr ⟨hh,he⟩)
    · exact Or.inr ((mem_armRightTrace S w i ⟨t,h⟩).mpr ⟨hh,he⟩)
  · rintro ⟨h,hl|hr⟩
    · exact ⟨h,((mem_armLeftTrace S w i ⟨t,h⟩).mp hl).1⟩
    · exact ⟨h,((mem_armRightTrace S w i ⟨t,h⟩).mp hr).1⟩

theorem spiderRunEquiv_same_arm_key {S : VS} (i : Fin m)
    (a b : Fin (ell i/2)) (ha : pairOccupied S ⟨i,a⟩) (hb : pairOccupied S ⟨i,b⟩) :
    (spiderRunEquiv S ⟨⟨i,a⟩,ha⟩).1 = (spiderRunEquiv S ⟨⟨i,b⟩,hb⟩).1 ↔
      Joined (armOccupancy S i) a.val b.val := by
  let A : ArmOcc S i := ⟨a.val,⟨a.isLt,⟨a.isLt,ha⟩⟩⟩
  let B : ArmOcc S i := ⟨b.val,⟨b.isLt,⟨b.isLt,hb⟩⟩⟩
  change (⟨i,⟨first A,first_idempotent A⟩⟩ : SpiderRunStart S) =
      (⟨i,⟨first B,first_idempotent B⟩⟩ : SpiderRunStart S) ↔ _
  constructor
  · intro h
    apply (first_eq_iff A B).mp
    have hh := heq_iff_eq.mp (Sigma.ext_iff.mp h).2
    exact congrArg Subtype.val hh
  · intro h
    exact congrArg (Sigma.mk i) (Subtype.ext ((first_eq_iff A B).mpr h))

theorem finalRun_right_unique {S : VS} {j : SpiderRunStart S}
    {w : RunWords.Word (spiderRunLength S j)}
    (h : finalRunFamily S j w) (a b : Fin (spiderRunLength S j))
    (ha : w a = true) (hb : w b = true) : a = b := by
  classical
  unfold finalRunFamily at h
  split at h
  · exact Bool.noConfusion (ha.symm.trans (h a))
  · rcases h with h|⟨x,_,h⟩
    · exact Bool.noConfusion (ha.symm.trans (h a))
    · have hax : a = x := Classical.byContradiction
        (fun hn => Bool.noConfusion (ha.symm.trans (h a hn)))
      have hbx : b = x := Classical.byContradiction
        (fun hn => Bool.noConfusion (hb.symm.trans (h b hn)))
      exact hax.trans hbx.symm

theorem separated_actual_arm {S : VS} {w : OccupiedIndex S → Bool}
    (h : ∀ j, finalRunFamily S j (runWordAt S w j)) (i : Fin m) :
    RightSeparated (armLeftTrace S w i) (armRightTrace S w i) := by
  apply (rightSeparated_iff_noJoined _ _).mpr
  intro a ha b hb hab hJ
  obtain ⟨ha',ha⟩ := (mem_armRightTrace S w i a).mp ha
  obtain ⟨hb',hb⟩ := (mem_armRightTrace S w i b).mp hb
  have hJA : Joined (armOccupancy S i) a.val b.val := fun t h1 h2 =>
    (armOccupancy_iff_trace S w i t).mpr (hJ t h1 h2)
  let p : OccupiedIndex S := ⟨⟨i,a⟩,ha'⟩
  let q : OccupiedIndex S := ⟨⟨i,b⟩,hb'⟩
  have hk : (spiderRunEquiv S p).1 = (spiderRunEquiv S q).1 :=
    (spiderRunEquiv_same_arm_key i a b ha' hb').mpr hJA
  have hP := runWordAt_roundtrip S w p
  have hQ := runWordAt_roundtrip S w q
  have h1 := spiderRunEquiv_position S p
  have h2 := spiderRunEquiv_position S q
  generalize ep : spiderRunEquiv S p = x at hk hP h1
  generalize eq : spiderRunEquiv S q = y at hk hQ h2
  obtain ⟨j,u⟩ := x
  obtain ⟨k,v⟩ := y
  change j = k at hk
  subst k
  have hv : u = v := finalRun_right_unique (h j) u v (hP.trans ha) (hQ.trans hb)
  change a.val = j.2.val.val + u.val at h1
  change b.val = j.2.val.val + v.val at h2
  change a.val < b.val at hab
  rw [hv] at h1
  omega

theorem run_end_iff_joined_terminal {S : VS} (i : Fin m)
    (a : Fin (ell i/2)) (ha : pairOccupied S ⟨i,a⟩) :
    let j := (spiderRunEquiv S ⟨⟨i,a⟩,ha⟩).1
    j.2.val.val + spiderRunLength S j = ell i / 2 ↔
      Joined (armOccupancy S i) a.val (ell i / 2 - 1) := by
  let A : ArmOcc S i := ⟨a.val,⟨a.isLt,⟨a.isLt,ha⟩⟩⟩
  let f := first A
  let N := ell i / 2
  let R := OccupiedRuns.run N (armOccupancy S i) f.val
  let hR := run_nonempty f.property.1 f.property.2
  let lo := R.min' hR
  let hi := R.max' hR
  change f.val + (hi+1-lo) = N ↔ Joined (armOccupancy S i) a.val (N-1)
  have he : lo = f.val := congrArg Subtype.val (first_idempotent A)
  have hLe : lo ≤ hi := Finset.min'_le _ _ (Finset.max'_mem _ hR)
  have hHi : hi < N := (mem_run.mp (Finset.max'_mem R hR)).1
  have hF := joined_first A
  have hLo : f.val < N := f.property.1
  have hPos : 0 < N := Nat.zero_lt_of_lt a.isLt
  constructor
  · intro hn
    have hh : N-1 ∈ R := (run_interval hR _).mpr ⟨by change lo ≤ N-1; omega,by change N-1 ≤ hi; omega⟩
    exact joined_trans hF (mem_run.mp hh).2
  · intro hn
    have hJ : Joined (armOccupancy S i) f.val (N-1) :=
      joined_trans (joined_comm.mp hF) hn
    have hh : N-1 ∈ R := mem_run.mpr ⟨by omega,hJ⟩
    have hMax : N-1 ≤ hi := Finset.le_max' _ _ hh
    omega

def ArmBoundary (S : VS) (i : Fin m) : Prop :=
  (Has S .centre ∧ ell i % 2 = 0) ∨ ∃ h : ell i % 2 = 1, Has S (terminalSingle i h)

theorem run_forced_iff_terminalRight {S : VS} (w : OccupiedIndex S → Bool) (i : Fin m)
    (a : Fin (ell i/2)) (ha : pairOccupied S ⟨i,a⟩) :
    RunForced S (spiderRunEquiv S ⟨⟨i,a⟩,ha⟩).1 ↔
      ArmBoundary S i ∧ TerminalRight (armLeftTrace S w i) (armRightTrace S w i) a := by
  unfold RunForced ArmBoundary
  have hA := run_end_iff_joined_terminal (S:=S) i a ha
  dsimp only at hA
  change (_ = ell i/2 ∧ _) ↔ _ ∧ _
  rw [hA,terminalRight_iff_joined_last]
  have hEq : Joined (armOccupancy S i) a.val (ell i/2-1) ↔
      Joined (LRoccupied (armLeftTrace S w i) (armRightTrace S w i)) a.val (ell i/2-1) := by
    unfold Joined
    exact ⟨fun h t ht ht' => (armOccupancy_iff_trace S w i t).mp (h t ht ht'),
      fun h t ht ht' => (armOccupancy_iff_trace S w i t).mpr (h t ht ht')⟩
  exact and_comm.trans (and_congr_right (fun _ => hEq))

theorem actual_no_lastGap {S : VS} {w : OccupiedIndex S → Bool}
    (h : ∀ j, finalRunFamily S j (runWordAt S w j)) (i : Fin m)
    (hB : ArmBoundary S i) (a : Fin (ell i/2)) (ha : a ∈ armRightTrace S w i) :
    ¬ LastGap (armLeftTrace S w i) a := by
  intro hLast
  have ht := (terminalRight_iff_lastGap _ _ (disjoint_armTraces S w i)
    (separated_actual_arm h i) a ha).mpr hLast
  obtain ⟨ha',hr⟩ := (mem_armRightTrace S w i a).mp ha
  let p : OccupiedIndex S := ⟨⟨i,a⟩,ha'⟩
  have hf := (run_forced_iff_terminalRight w i a ha').mpr ⟨hB,ht⟩
  have hF := h (spiderRunEquiv S p).1
  rw [finalRunFamily,ite_eq_left hf] at hF
  have hl := hF (spiderRunEquiv S p).2
  rw [runWordAt_roundtrip] at hl
  exact Bool.noConfusion (hr.symm.trans hl)

theorem right_word_same_run_unique {S : VS} {w : OccupiedIndex S → Bool}
    (h : ∀ i, RightSeparated (armLeftTrace S w i) (armRightTrace S w i))
    (j : SpiderRunStart S) (a b : Fin (spiderRunLength S j))
    (ha : runWordAt S w j a = true) (hb : runWordAt S w j b = true) : a = b := by
  have contra (a b : Fin (spiderRunLength S j))
      (ha : runWordAt S w j a = true) (hb : runWordAt S w j b = true) (hlt : a.val < b.val) : False := by
    let p := (spiderRunEquiv S).symm ⟨j,a⟩
    let q := (spiderRunEquiv S).symm ⟨j,b⟩
    have hp : p.val.1 = j.1 := spiderRunEquiv_inv_arm S j a
    have hq : q.val.1 = j.1 := spiderRunEquiv_inv_arm S j b
    have hpp := spiderRunEquiv_inv_position S j a
    have hqq := spiderRunEquiv_inv_position S j b
    change w p = true at ha
    change w q = true at hb
    let x : Fin (ell j.1/2) := ⟨p.val.2.val,by
      have hh := p.val.2.isLt
      have hh' := congrArg (fun i => ell i / 2) hp
      omega⟩
    let y : Fin (ell j.1/2) := ⟨q.val.2.val,by
      have hh := q.val.2.isLt
      have hh' := congrArg (fun i => ell i / 2) hq
      omega⟩
    have eP : p.val = ⟨j.1,x⟩ := Sigma.ext hp ((Fin.heq_ext_iff (congrArg (fun i => ell i / 2) hp)).mpr rfl)
    have eQ : q.val = ⟨j.1,y⟩ := Sigma.ext hq ((Fin.heq_ext_iff (congrArg (fun i => ell i / 2) hq)).mpr rfl)
    have hP : pairOccupied S ⟨j.1,x⟩ := eP ▸ p.property
    have hQ : pairOccupied S ⟨j.1,y⟩ := eQ ▸ q.property
    have ep : p = ⟨⟨j.1,x⟩,hP⟩ := Subtype.ext eP
    have eq : q = ⟨⟨j.1,y⟩,hQ⟩ := Subtype.ext eQ
    have hx : x ∈ armRightTrace S w j.1 := (mem_armRightTrace S w j.1 x).mpr ⟨hP,ep ▸ ha⟩
    have hy : y ∈ armRightTrace S w j.1 := (mem_armRightTrace S w j.1 y).mpr ⟨hQ,eq ▸ hb⟩
    have hxy : x < y := by
      change p.val.2.val < q.val.2.val
      change p.val.2.val = j.2.val.val + a.val at hpp
      change q.val.2.val = j.2.val.val + b.val at hqq
      omega
    have hk : (spiderRunEquiv S p).1 = (spiderRunEquiv S q).1 := by simp [p,q]
    rw [ep,eq] at hk
    have hj := (spiderRunEquiv_same_arm_key j.1 x y hP hQ).mp hk
    exact (rightSeparated_iff_noJoined _ _).mp (h j.1) x hx y hy hxy
      (fun t h1 h2 => (armOccupancy_iff_trace S w j.1 t).mp (hj t h1 h2))
  apply Fin.ext
  rcases Nat.lt_trichotomy a.val b.val with hh|hh|hh
  · exact (contra a b ha hb hh).elim
  · exact hh
  · exact (contra b a hb ha hh).elim

theorem finalRun_iff_armTraces (S : VS) (w : OccupiedIndex S → Bool) :
    (∀ j, finalRunFamily S j (runWordAt S w j)) ↔
      (∀ i, RightSeparated (armLeftTrace S w i) (armRightTrace S w i)) ∧
        ∀ i, ArmBoundary S i → ∀ a ∈ armRightTrace S w i, ¬ LastGap (armLeftTrace S w i) a := by
  classical
  constructor
  · intro h
    exact ⟨separated_actual_arm h,actual_no_lastGap h⟩
  · rintro ⟨hSep,hB⟩ j
    have hUni := right_word_same_run_unique hSep j
    unfold finalRunFamily
    by_cases hF : RunForced S j
    · rw [ite_eq_left hF]
      intro a
      cases ha : runWordAt S w j a with
      | false => rfl
      | true =>
        let p := (spiderRunEquiv S).symm ⟨j,a⟩
        rcases ep : p with ⟨⟨i,x⟩,hx⟩
        have hK : (spiderRunEquiv S ⟨⟨i,x⟩,hx⟩).1 = j := by
          rw [← ep]
          simp [p]
        have hr : w ⟨⟨i,x⟩,hx⟩ = true := by simpa [runWordAt,p,ep] using ha
        have hR : x ∈ armRightTrace S w i := (mem_armRightTrace S w i x).mpr ⟨hx,hr⟩
        have hF' : RunForced S (spiderRunEquiv S ⟨⟨i,x⟩,hx⟩).1 := hK.symm ▸ hF
        obtain ⟨hBd,ht⟩ := (run_forced_iff_terminalRight w i x hx).mp hF'
        have hLast := (terminalRight_iff_lastGap _ _ (disjoint_armTraces S w i) (hSep i) x hR).mp ht
        exact (hB i hBd x hR hLast).elim
    · rw [ite_eq_right hF]
      by_cases hR : ∃ a, runWordAt S w j a = true
      · obtain ⟨a,ha⟩ := hR
        refine Or.inr ⟨a,ha,fun b hb => ?_⟩
        cases hh : runWordAt S w j b
        · rfl
        · exact (hb (hUni b a hh ha)).elim
      · exact Or.inl (fun a => by
          cases hh : runWordAt S w j a
          · rfl
          · exact (hR ⟨a,hh⟩).elim)

#print axioms finalRun_iff_armTraces

end General.Strict
