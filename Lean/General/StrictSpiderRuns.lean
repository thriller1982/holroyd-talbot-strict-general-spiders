module

/- SPDX-License-Identifier: MIT -/
public import General.StrictSliceWords
public import General.StrictOccupiedRuns

@[expose] public section

namespace General.Strict

open PairSeat OccupiedRuns

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "VS" => VertexSet ell

def armOccupancy (S : VS) (i : Fin m) (t : ℕ) : Prop :=
  ∃ h : t < ell i / 2, pairOccupied S ⟨i,⟨t,h⟩⟩

abbrev ArmOcc (S : VS) (i : Fin m) := Occupied (ell i / 2) (armOccupancy S i)
abbrev ArmRunStart (S : VS) (i : Fin m) := RunStart (ell i / 2) (armOccupancy S i)
abbrev SpiderRunStart (S : VS) := Σ i : Fin m, ArmRunStart S i

theorem armOcc_mem {S : VS} (p : OccupiedIndex S) :
    p.val.2.val < ell p.val.1 / 2 ∧ armOccupancy S p.val.1 p.val.2.val :=
  ⟨p.val.2.isLt,⟨p.val.2.isLt,p.property⟩⟩

def armOccEquiv (S : VS) : OccupiedIndex S ≃ Σ i : Fin m, ArmOcc S i where
  toFun p := ⟨p.val.1,⟨p.val.2.val,armOcc_mem p⟩⟩
  invFun p := ⟨⟨p.1,⟨p.2.val,p.2.property.1⟩⟩,by
    obtain ⟨_,h⟩ := p.2.property.2
    exact h⟩
  left_inv p := by cases p with | mk p _ => cases p; rfl
  right_inv p := by cases p; rfl

noncomputable def spiderRunLength (S : VS) (j : SpiderRunStart S) : ℕ :=
  let a := j.2.val
  let h := run_nonempty a.property.1 a.property.2
  (run (ell j.1 / 2) (armOccupancy S j.1) a.val).max' h + 1 -
    (run (ell j.1 / 2) (armOccupancy S j.1) a.val).min' h

/-- In physical leaf-to-hub order the occupied coordinates are partitioned
    into arms and, within each arm, consecutive nonempty runs. -/
noncomputable def spiderRunEquiv (S : VS) :
    OccupiedIndex S ≃ Σ j : SpiderRunStart S, Fin (spiderRunLength S j) :=
  (armOccEquiv S).trans <| (Equiv.sigmaCongrRight fun i =>
    (runPartition (n := ell i / 2) (O := armOccupancy S i)).trans <|
      Equiv.sigmaCongrRight fun a => (runIndex (run_nonempty a.val.property.1
        a.val.property.2)).symm).trans <| (Equiv.sigmaAssoc (fun i a => Fin (spiderRunLength S ⟨i,a⟩))).symm

theorem spiderRunEquiv_inv_arm (S : VS) (j : SpiderRunStart S)
    (t : Fin (spiderRunLength S j)) :
    ((spiderRunEquiv S).symm ⟨j,t⟩).val.1 = j.1 := rfl

theorem spiderRunEquiv_inv_position (S : VS) (j : SpiderRunStart S)
    (t : Fin (spiderRunLength S j)) :
    ((spiderRunEquiv S).symm ⟨j,t⟩).val.2.val = j.2.val.val + t.val := by
  have hm : (run (ell j.1 / 2) (armOccupancy S j.1) j.2.val.val).min'
      (run_nonempty j.2.val.property.1 j.2.val.property.2) = j.2.val.val :=
    congrArg Subtype.val j.2.property
  change (run (ell j.1 / 2) (armOccupancy S j.1) j.2.val.val).min' _ + t.val = _
  rw [hm]

theorem spiderRunEquiv_arm (S : VS) (p : OccupiedIndex S) :
    (spiderRunEquiv S p).1.1 = p.val.1 := rfl

theorem spiderRunEquiv_position (S : VS) (p : OccupiedIndex S) :
    p.val.2.val = (spiderRunEquiv S p).1.2.val.val + (spiderRunEquiv S p).2.val := by
  have h := spiderRunEquiv_inv_position S (spiderRunEquiv S p).1 (spiderRunEquiv S p).2
  rw [Sigma.eta,Equiv.symm_apply_apply] at h
  exact h

theorem spiderRunEquiv_start_eq {S : VS} (p q : OccupiedIndex S)
    (hArm : p.val.1 = q.val.1) (hNext : q.val.2.val = p.val.2.val+1) :
    (spiderRunEquiv S p).1 = (spiderRunEquiv S q).1 := by
  rcases p with ⟨⟨i,a⟩,hp⟩
  rcases q with ⟨⟨j,b⟩,hq⟩
  change i = j at hArm
  change b.val = a.val + 1 at hNext
  subst j
  apply congrArg (Sigma.mk i)
  apply Subtype.ext
  apply (first_eq_iff _ _).mpr
  change Joined (armOccupancy S i) a.val b.val
  rw [hNext]
  apply joined_adjacent
  · exact ⟨a.isLt,hp⟩
  · exact hNext ▸ (⟨b.isLt,hq⟩ : armOccupancy S i b.val)

theorem spiderRunEquiv_next {S : VS} (p q : OccupiedIndex S)
    (hArm : p.val.1 = q.val.1) (hNext : q.val.2.val = p.val.2.val+1) :
    (spiderRunEquiv S q).2.val = (spiderRunEquiv S p).2.val+1 := by
  have h := congrArg (fun j : SpiderRunStart S => j.2.val.val)
    (spiderRunEquiv_start_eq p q hArm hNext)
  have hp := spiderRunEquiv_position S p
  have hq := spiderRunEquiv_position S q
  omega

theorem spiderRunEquiv_inv_adjacent (S : VS) (j : SpiderRunStart S)
    (a b : Fin (spiderRunLength S j)) (h : b.val = a.val+1) :
    let p := (spiderRunEquiv S).symm ⟨j,a⟩
    let q := (spiderRunEquiv S).symm ⟨j,b⟩
    p.val.1 = q.val.1 ∧ q.val.2.val = p.val.2.val+1 := by
  dsimp only
  constructor
  · rw [spiderRunEquiv_inv_arm,spiderRunEquiv_inv_arm]
  · rw [spiderRunEquiv_inv_position,spiderRunEquiv_inv_position,h,Nat.add_assoc]

/-- If an occupied vertex is the terminal pair on its arm, it must be
    the final coordinate of its own run. -/
theorem spiderRun_terminal_last (S : VS) (j : SpiderRunStart S)
    (t : Fin (spiderRunLength S j))
    (h : j.2.val.val + t.val + 1 = ell j.1 / 2) :
    t.val + 1 = spiderRunLength S j := by
  by_contra ht
  have ht' : t.val+1 < spiderRunLength S j := by have := t.isLt; omega
  let t' : Fin (spiderRunLength S j) := ⟨t.val+1,ht'⟩
  let q := (spiderRunEquiv S).symm ⟨j,t'⟩
  have hLen := q.val.2.isLt
  have hA : q.val.1 = j.1 := spiderRunEquiv_inv_arm S j t'
  have hP : q.val.2.val = j.2.val.val + (t.val+1) := spiderRunEquiv_inv_position S j t'
  have hL : ell q.val.1 / 2 = ell j.1 / 2 := congrArg (fun i => ell i / 2) hA
  omega

#print axioms spiderRunEquiv_start_eq
#print axioms spiderRun_terminal_last

end General.Strict
