module

/- SPDX-License-Identifier: MIT -/
public import General.StrictShiftSlices

@[expose] public section

namespace General.Strict

variable {m : ℕ} {ell : Fin m → ℕ}

theorem pairLeft_noEdge (p q : PairIndex ell) : ¬ Edge (pairLeft p) (pairLeft q) :=
  selected_vertices_no_edge (selected_pair_left p) (selected_pair_left q)

theorem pairRight_noEdge (p q : PairIndex ell) : ¬ Edge (pairRight p) (pairRight q) := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  intro h
  change i=j ∧
    ((ell i-2-2*a.val)+1 = ell j-2-2*b.val ∨
      (ell j-2-2*b.val)+1 = ell i-2-2*a.val) at h
  obtain ⟨rfl,he⟩ := h
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- A right coordinate sees exactly its own left coordinate and the next
    left coordinate inward on that leg. -/
theorem pairRight_pairLeft_edge_iff (p q : PairIndex ell) :
    Edge (pairRight p) (pairLeft q) ↔
      p.1=q.1 ∧ (q.2.val=p.2.val ∨ q.2.val=p.2.val+1) := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  change (i=j ∧
    ((ell i-2-2*a.val)+1 = ell j-1-2*b.val ∨
      (ell j-1-2*b.val)+1 = ell i-2-2*a.val)) ↔
      i=j ∧ (b.val=a.val ∨ b.val=a.val+1)
  constructor
  · rintro ⟨rfl,he⟩
    have ha := a.isLt
    have hb := b.isLt
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,he⟩
    have ha := a.isLt
    have hb := b.isLt
    exact ⟨rfl,by omega⟩

theorem centre_pair_noEdge_left (p : PairIndex ell) : ¬ Edge .centre (pairLeft p) := by
  change ell p.1-1-2*p.2.val ≠ 0
  have h := p.2.isLt
  omega

theorem centre_pair_right_iff (p : PairIndex ell) :
    Edge .centre (pairRight p) ↔ ell p.1%2=0 ∧ p.2.val+1=ell p.1/2 := by
  change ell p.1-2-2*p.2.val=0 ↔ ell p.1%2=0 ∧ p.2.val+1=ell p.1/2
  have h := p.2.isLt
  omega

def terminalSingle (i : Fin m) (h : ell i%2=1) : Vertex ell :=
  .arm i ⟨0,by omega⟩

theorem terminalSingle_lone (i : Fin m) (h : ell i%2=1) :
    loneCoordinate (terminalSingle i h) := by
  rintro ⟨j,a⟩
  constructor
  · intro he
    change Vertex.arm i (⟨0,by omega⟩ : Fin (ell i)) =
      Vertex.arm j (⟨ell j-1-2*a.val,by have := a.isLt; omega⟩ : Fin (ell j)) at he
    have eqi : i=j := by injection he
    subst j
    have hd : (0 : ℕ) = ell i-1-2*a.val := congrArg (fun x : Vertex ell => match x with
      | .centre => 0
      | .arm _ b => b.val) he
    have ha := a.isLt
    omega
  · intro he
    change Vertex.arm i (⟨0,by omega⟩ : Fin (ell i)) =
      Vertex.arm j (⟨ell j-2-2*a.val,by have := a.isLt; omega⟩ : Fin (ell j)) at he
    have eqi : i=j := by injection he
    subst j
    have hd : (0 : ℕ) = ell i-2-2*a.val := congrArg (fun x : Vertex ell => match x with
      | .centre => 0
      | .arm _ b => b.val) he
    have ha := a.isLt
    omega

theorem terminalSingle_pair_edge_iff (i : Fin m) (h : ell i%2=1) (p : PairIndex ell) :
    Edge (pairRight p) (terminalSingle i h) ↔ p.1=i ∧ p.2.val+1=ell i/2 := by
  obtain ⟨j,a⟩ := p
  change (j=i ∧ ((ell j-2-2*a.val)+1=0 ∨ 0+1=ell j-2-2*a.val)) ↔ j=i ∧ a.val+1=ell i/2
  constructor <;> rintro ⟨rfl,he⟩ <;> have ha := a.isLt <;> exact ⟨rfl,by omega⟩

theorem terminalSingle_pairLeft_noEdge (i : Fin m) (h : ell i%2=1) (p : PairIndex ell) :
    ¬ Edge (pairLeft p) (terminalSingle i h) := by
  obtain ⟨j,a⟩ := p
  intro he
  change j=i ∧ ((ell j-1-2*a.val)+1=0 ∨ 0+1=ell j-1-2*a.val) at he
  obtain ⟨rfl,he⟩ := he
  have ha := a.isLt
  omega

theorem centre_terminalSingle_edge (i : Fin m) (h : ell i%2=1) :
    Edge .centre (terminalSingle i h) := rfl

theorem loneCoordinate_iff (v : Vertex ell) :
    loneCoordinate v ↔ v = .centre ∨ ∃ (i : Fin m) (h : ell i % 2 = 1), v = terminalSingle i h := by
  constructor
  · intro hv
    cases v with
    | centre => exact Or.inl rfl
    | arm i j =>
      by_cases h : ell i % 2 = 1 ∧ j.val = 0
      · exact Or.inr ⟨i,h.1,congrArg (Vertex.arm i) (Fin.ext h.2)⟩
      have hj := j.isLt
      let a := (ell i - 1 - j.val) / 2
      have ha : a < ell i / 2 := by dsimp [a]; omega
      let p : PairIndex ell := ⟨i,⟨a,ha⟩⟩
      by_cases hpar : (ell i - 1 - j.val) % 2 = 0
      · exact ((hv p).1 (congrArg (Vertex.arm i) (Fin.ext (by
          change j.val = ell i - 1 - 2*a
          dsimp [a]
          omega)))).elim
      · exact ((hv p).2 (congrArg (Vertex.arm i) (Fin.ext (by
          change j.val = ell i - 2 - 2*a
          dsimp [a]
          omega)))).elim
  · rintro (rfl|⟨i,h,rfl⟩)
    · rintro ⟨j,a⟩
      constructor <;> intro h <;> cases h
    · exact terminalSingle_lone i h

theorem terminalSingles_noEdge (i j : Fin m) (hi : ell i%2=1) (hj : ell j%2=1) :
    ¬ Edge (terminalSingle i hi) (terminalSingle j hj) := by
  change ¬ (i = j ∧ ((0 : ℕ)+1=0 ∨ (0 : ℕ)+1=0))
  omega

#print axioms pairRight_pairLeft_edge_iff
#print axioms terminalSingle_pair_edge_iff
#print axioms loneCoordinate_iff

end General.Strict
